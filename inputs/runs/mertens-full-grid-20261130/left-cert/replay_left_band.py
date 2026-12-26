#!/usr/bin/env python3
"""Generate and replay left-band coefficient buckets, 2-pass integer FFT, and Horner checks."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import glob
import json
from math import ceil, factorial
import os
import pathlib
import re
from struct import Struct
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "fft"))
from replay_fast import FIXED, list_expr, powers, product, transform, twiddle_seeds, word

SCALE = 1 << 60
AMP_SCALE = 1 << 128
DENOM = 200_000_000
HALF_PI_NUM = 1811004864519280711
TWO_PI_NUM = 7244019458077122842
NUM_BINS = 180_250
TERMS = 7
PAIR = Struct("<qq")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

BANDS = {
    0: (10**12, 2 * 10**12, 11, 31856398438799901765, 1453635, 2907270),
    1: (2 * 10**12, 5428 * 10**9, 10, 32655542729125067743, 523461, 1046923),
    2: (5428 * 10**9, 1473 * 10**10, 10, 33806646723783898454, 523405, 1046810),
    3: (1473 * 10**10, 4 * 10**13, 10, 34957626118859847114, 523760, 1047521),
    4: (2422 * 10**10, 4008 * 10**10, 10, 35821271148134735872, 264000, 528000),
}

AMP_COEFFS = [
    (1 if m % 2 == 0 else -1) * (24 * (2 * m + 2) * AMP_SCALE) // factorial(m + 4)
    for m in range(32)
]


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def tdiv(a: int, b: int) -> int:
    """Lean Int.div (`/`) semantics: Euclidean floor division for b > 0."""
    assert b > 0
    return a // b


def amp_poly(g_code: int) -> tuple[int, int]:
    a_re = tdiv(486 * AMP_SCALE, 200_000_000)
    a_im = tdiv(486 * g_code * AMP_SCALE, 100_000_000 * DENOM)
    z_re = tdiv(AMP_SCALE, 2)
    z_im = tdiv(g_code * AMP_SCALE, DENOM)
    acc_re, acc_im = 0, 0
    for c in reversed(AMP_COEFFS):
        p_re = tdiv(a_re * acc_re - a_im * acc_im, AMP_SCALE)
        p_im = tdiv(a_re * acc_im + a_im * acc_re, AMP_SCALE)
        acc_re = c + p_re
        acc_im = p_im
    d = z_re * z_re + z_im * z_im
    q_re = tdiv((acc_re * z_re + acc_im * z_im) * AMP_SCALE, d)
    q_im = tdiv((acc_im * z_re - acc_re * z_im) * AMP_SCALE, d)
    return tdiv(q_re, 1 << 68), tdiv(q_im, 1 << 68)


def rotate(q: int, z: tuple[int, int]) -> tuple[int, int]:
    a, b = z
    return ((a, b), (-b, a), (-a, -b), (b, -a))[q % 4]


def cmul(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (
        tdiv(a[0] * b[0] - a[1] * b[1], SCALE),
        tdiv(a[0] * b[1] + a[1] * b[0], SCALE),
    )


FACT = [factorial(j) for j in range(16)]


def phase_approx(origin_num: int, center_num: int, g_code: int, m: int, q: int) -> tuple[int, int]:
    x = (
        tdiv(g_code * origin_num, DENOM)
        - tdiv(m * TWO_PI_NUM * center_num, SCALE)
        - q * HALF_PI_NUM
    )
    acc_re, acc_im = 0, 0
    xp = 1
    sp = 1
    for j in range(14):
        u = tdiv(xp * SCALE, sp * FACT[j])
        r = rotate(j, (u, 0))
        acc_re += r[0]
        acc_im += r[1]
        xp *= x
        sp *= SCALE
    return rotate(q, (acc_re, acc_im))


def load_brackets(root: pathlib.Path) -> list[tuple[int, int]]:
    dirs = [root / "zeros" / t for t in ("000001", "000129", "001025")]
    dirs += [
        pathlib.Path(p).parent
        for p in sorted(glob.glob(str(root / "left" / "narrow" / "[0-9]*" / "manifest.json")))
        if int(pathlib.Path(p).parent.name) <= 24449
    ]
    dirs += [
        pathlib.Path(p).parent
        for p in sorted(glob.glob(str(root / "zeros" / "[0-9]*" / "manifest.json")))
        if int(pathlib.Path(p).parent.name) >= 24577
    ]
    dirs += [
        pathlib.Path(p).parent
        for p in sorted(glob.glob(str(root / "left" / "coverage" / "[0-9]*" / "manifest.json")))
        if int(pathlib.Path(p).parent.name) != 2001017
    ]
    dirs.sort(key=lambda b: int(b.name))
    out = []
    for d in dirs:
        out.extend(json.loads((d / "manifest.json").read_text())["brackets"])
    assert len(out) == 2_001_052
    return out


def get_amps(root: pathlib.Path, brackets: list[tuple[int, int]]) -> list[tuple[int, int]]:
    cache = root / "left-cert" / "amps.bin"
    if cache.is_file() and cache.stat().st_size == len(brackets) * PAIR.size:
        return list(PAIR.iter_unpack(cache.read_bytes()))
    print("Computing 2,001,052 ampPoly witnesses...", flush=True)
    amps = [amp_poly(a + b) for a, b in brackets]
    buf = bytearray(len(amps) * PAIR.size)
    for i, (re, im) in enumerate(amps):
        PAIR.pack_into(buf, i * PAIR.size, re, im)
    cache.parent.mkdir(parents=True, exist_ok=True)
    cache.write_bytes(buf)
    return amps


def compute_buckets(
    band_id: int, brackets: list[tuple[int, int]], amps: list[tuple[int, int]]
):
    lo, hi, lv, origin_num, center_int, cells = BANDS[band_id]
    center_num = center_int * (SCALE >> (2 * lv))
    sums = [[(0, 0) for _ in range(NUM_BINS)] for _ in range(TERMS)]
    bins_items: list[list[tuple[int, tuple[int, int]]]] = [[] for _ in range(NUM_BINS)]
    for (a, b), amp in _zip_strict(brackets, amps):
        g_code = a + b
        m = (g_code * SCALE + DENOM * TWO_PI_NUM // 2) // (DENOM * TWO_PI_NUM)
        assert 0 <= m < NUM_BINS, f"bin {m} out of range"
        res = tdiv(g_code * SCALE, DENOM) - m * TWO_PI_NUM
        assert abs(res) <= 3142000 * SCALE // 1000000
        large = tdiv(g_code * origin_num, DENOM) - tdiv(m * TWO_PI_NUM * center_num, SCALE)
        q = (large + HALF_PI_NUM // 2) // HALF_PI_NUM
        assert 0 <= q < 40_000_000, f"turns {q} out of range"
        ph_num = large - q * HALF_PI_NUM
        assert abs(ph_num) <= SCALE, f"phaseNum {ph_num} out of range"
        w_packed = g_code | (m << 48) | (q << 66)
        bins_items[m].append((w_packed, amp))
        ph = phase_approx(origin_num, center_num, g_code, m, q)
        base = cmul(amp, ph)
        rp = 1
        sp = 1
        for p in range(TERMS):
            z = rotate(p, base)
            den = sp * FACT[p]
            m_re = tdiv(z[0] * rp, den)
            m_im = tdiv(z[1] * rp, den)
            sx, sy = sums[p][m]
            sums[p][m] = (sx + m_re, sy + m_im)
            rp *= res
            sp *= SCALE
    return bins_items, sums, origin_num, center_num


def row_tree_expr(slices: list[list[int]]) -> str:
    n = len(slices)
    if n == 1:
        return "RowTree.leaf " + list_expr(str(w) for w in slices[0])
    mid = n // 2
    return f"RowTree.node ({row_tree_expr(slices[:mid])}) ({row_tree_expr(slices[mid:])})"


def run_fft_band(root: pathlib.Path, band_id: int, sums, jobs: int):
    _, _, lv, _, center_int, cells = BANDS[band_id]
    width = 1 << lv
    n_fft = width * width
    seeds = list(twiddle_seeds(2 * lv))
    twiddles = [powers(seeds[l], 1 << l) for l in range(lv)]
    geom_name = f"leftGeom{lv}"

    band_dir = root / "left-cert" / f"band{band_id}"
    src_dir = band_dir / "src"
    lib_dir = band_dir / "lib"
    log_dir = band_dir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_bin = os.environ.get("LAKE_BIN", "lake")
    project = pathlib.Path(os.environ.get("MERTENS_MATHLIB_DIR", str(root)))
    lake_lp_file = root / "left-cert" / "lake_lean_path.txt"
    if lake_lp_file.is_file():
        lake_lp = lake_lp_file.read_text().strip()
    else:
        lake_lp = subprocess.check_output(
            [lake_bin, "env", "printenv", "LEAN_PATH"], cwd=project, text=True
        ).strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / "lib"),
        str(root / "fft-analytic" / "lib"),
        str(root / "left-screen-horner" / "lib"),
        str(root / "left-dft" / "lib"),
        str(root / "left-linked" / "lib"),
        str(root / "analytic" / "lib"),
        str(root / "zeros" / "000001" / "lib"),
        str(root / "zeta-replay-436"),
        lake_lp,
    ])
    env = dict(os.environ, LEAN_PATH=lean_path)

    def compile_lean(name: str, text: str, expected_theorems: set[str]):
        src = src_dir / f"{name}.lean"
        olean = lib_dir / f"{name}.olean"
        log = log_dir / f"{name}.log"
        if olean.is_file() and log.is_file():
            txt = log.read_text()
            audits = re.findall(
                r"'(MertensFullGrid\.LeftCert\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
                txt,
            )
            if {t for t, _ in audits} == expected_theorems and not any(
                {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
            ):
                return
        src.write_text(text)
        res = None
        for attempt in range(3):
            res = subprocess.run(
                [lean_bin, "-j1", f"--root={src_dir}", "-o", str(olean), str(src)],
                cwd=project, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            if res.returncode == 0:
                break
            if res.stdout.strip():
                break
            print(f"[RETRY] {name} exited rc={res.returncode} with empty output (attempt {attempt + 1}/3)", flush=True)
        log.write_text(res.stdout)
        if res.returncode != 0:
            raise RuntimeError(f"{name} failed (rc={res.returncode}):\n{res.stdout}")
        audits = re.findall(
            r"'(MertensFullGrid\.LeftCert\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
            res.stdout,
        )
        if {t for t, _ in audits} != expected_theorems or any(
            {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
        ):
            raise RuntimeError(f"{name} axiom audit failed:\n{res.stdout}")

    col_stride = 16
    row_stride = 8
    if cells > n_fft:
        raise ValueError(f"cells {cells} exceeds width^2 {n_fft}")
    num_rows_needed = min(width, cells)

    # Store Horner references for all cells: horner_refs[p][j]
    horner_refs = [[0] * cells for _ in range(TERMS)]

    for p in range(TERMS):
        vec = sums[p]
        first_pass = [[(0, 0)] * width for _ in range(width)]
        col_tasks = []
        for c_start in range(0, width, col_stride):
            inputs, outputs = [], []
            for x in range(c_start, min(c_start + col_stride, width)):
                # Only entries with x + width * y < NUM_BINS can be nonzero
                max_y = (NUM_BINS - 1 - x) // width + 1 if x < NUM_BINS else 0
                raw = [vec[x + width * y] for y in range(max_y)] + [(0, 0)] * (width - max_y)
                out = transform(raw, twiddles)
                for y, val in enumerate(out):
                    first_pass[y][x] = val
                # Keep full-width column input (padded with (0, 0) -> zeroWord) for ColumnData.check
                inputs.append(raw)
                outputs.append(out)
            cname = f"B{band_id}M{p}Col{c_start:04d}"
            records = [
                "⟨" + list_expr(map(word, r)) + ",\n" + list_expr(map(word, o), array=True) + "⟩"
                for r, o in _zip_strict(inputs, outputs)
            ]
            lines = [
                "module",
                "public import LeftGeometry",
                "public import LeftRowCheck",
                "@[expose] public section",
                f"namespace MertensFullGrid.LeftCert.{cname}",
                "open MertensFullGrid.Fast MertensFullGrid.LeftCert",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 0",
            ]
            for i, rec in enumerate(records):
                lines.append(f"def record{i} : ColumnData := {rec}")
                lines.append(f"theorem check{i} : ColumnData.check {geom_name} record{i} = true := by decide +kernel")
            all_recs = list_expr(f"record{i}" for i in range(len(records)))
            chk_proofs = ", ".join(f"check{i}" for i in range(len(records)))
            col_slices = [
                [word(outputs[i][j]) for i in range(len(outputs))]
                for j in range(width)
            ]
            # Build 16 subtrees of size width//16 for fast elaboration
            sub_n = width // 16
            for b in range(16):
                lines.append(f"def rt{b} : RowTree := {row_tree_expr(col_slices[b * sub_n : (b + 1) * sub_n])}")
            def merge_rt(lo_b: int, hi_b: int) -> str:
                if hi_b - lo_b == 1:
                    return f"rt{lo_b}"
                mid_b = (lo_b + hi_b) // 2
                return f"RowTree.node ({merge_rt(lo_b, mid_b)}) ({merge_rt(mid_b, hi_b)})"
            lines.extend([
                f"def rowTree : RowTree := {merge_rt(0, 16)}",
                f"def records : List ColumnData := {all_recs}",
                f"theorem records_size : records.length = {len(records)} := by decide +kernel",
                f"theorem checked : records.all (ColumnData.check {geom_name}) = true := by",
                f"  simp only [records, List.all_cons, {chk_proofs}, List.all_nil, Bool.and_self]",
                f"theorem transpose_ok : (rowTree.isPerfect {lv} && (rowTree.toList == transposeCols {width} (records.map (fun c => c.output.toList)))) = true := by decide +kernel",
                f"theorem slice_eq (j : Nat) (hj : j < {width}) : records.map (fun c => c.output.getD j 0) = rowTree.get {lv} j :=",
                f"  rowTree_slice_eq (d := {lv}) transpose_ok hj",
                f"#print axioms records_size",
                f"#print axioms checked",
                f"#print axioms slice_eq",
                f"end MertensFullGrid.LeftCert.{cname}",
                "",
            ])
            exp = {
                f"MertensFullGrid.LeftCert.{cname}.records_size",
                f"MertensFullGrid.LeftCert.{cname}.checked",
                f"MertensFullGrid.LeftCert.{cname}.slice_eq",
            }
            col_tasks.append((cname, "\n".join(lines), exp))

        print(f"[Band {band_id} M{p}] Compiling {len(col_tasks)} column modules ({jobs} workers)...", flush=True)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(lambda t: compile_lean(*t), col_tasks))

        # Assemble columns list module
        col_imports = [t[0] for t in col_tasks]
        cols_mod = f"B{band_id}M{p}Columns"
        col_concat = " ++ ".join(f"{c}.records" for c in col_imports)
        col_checks = ", ".join(f"{c}.checked" for c in col_imports)
        col_sizes = ", ".join(f"{c}.records_size" for c in col_imports)
        raw_concat = " ++ ".join(f"{c}.rowTree.get {lv} j" for c in col_imports)
        slice_eqs = ", ".join(f"{c}.slice_eq j hj" for c in col_imports)
        cols_text = "\n".join([
            "module",
            *(f"public import {c}" for c in col_imports),
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{cols_mod}",
            "open MertensFullGrid.Fast MertensFullGrid.LeftCert",
            "set_option maxHeartbeats 0",
            f"def columns : List ColumnData := {col_concat}",
            f"theorem columns_length : columns.length = {width} := by",
            f"  simp only [columns, List.length_append, {col_sizes}]",
            f"theorem columns_checked : columns.all (ColumnData.check {geom_name}) = true := by",
            f"  simp only [columns, List.all_append, {col_checks}, Bool.and_self]",
            f"def rowRawFast (j : Nat) : List Nat := {raw_concat}",
            f"theorem rowRawFast_eq (j : Nat) (hj : j < {width}) : columns.map (fun c => c.output.getD j 0) = rowRawFast j := by",
            f"  unfold columns rowRawFast",
            f"  simp only [List.map_append, {slice_eqs}]",
            "#print axioms columns_length",
            "#print axioms columns_checked",
            "#print axioms rowRawFast_eq",
            f"end MertensFullGrid.LeftCert.{cols_mod}",
            "",
        ])
        compile_lean(cols_mod, cols_text, {
            f"MertensFullGrid.LeftCert.{cols_mod}.columns_length",
            f"MertensFullGrid.LeftCert.{cols_mod}.columns_checked",
            f"MertensFullGrid.LeftCert.{cols_mod}.rowRawFast_eq",
        })

        # Second pass: rows 0..num_rows_needed-1
        row_tasks = []
        for r_start in range(0, num_rows_needed, row_stride):
            r_end = min(r_start + row_stride, num_rows_needed)
            recs = []
            for j in range(r_start, r_end):
                step_seed = powers(seeds[-1], j + 1)[-1]
                factors = powers(step_seed, width)
                row_in = [product(w, z) for w, z in _zip_strict(factors, first_pass[j])]
                out = transform(row_in, twiddles)
                # Reference real parts for cells j + width * i < cells
                max_i = (cells - 1 - j) // width + 1
                refs = [out[i][0] for i in range(max_i)]
                for i in range(max_i):
                    horner_refs[p][j + width * i] = refs[i]
                recs.append((
                    j,
                    f"⟨{j},\n" + list_expr(map(word, out)) + ",\n" +
                    list_expr(f"({r})" for r in refs) + "⟩",
                ))
            rname = f"B{band_id}M{p}Row{r_start:04d}"
            lines = [
                "module",
                "public import LeftRowCheck",
                f"public import {cols_mod}",
                "@[expose] public section",
                f"namespace MertensFullGrid.LeftCert.{rname}",
                "open MertensFullGrid.Fast MertensFullGrid.LeftCert",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 0",
            ]
            for i, (j, rec) in enumerate(recs):
                lines.append(f"def record{i} : RowData := {rec}")
                lines.append(
                    f"theorem check{i} : leftRowCheck {geom_name} {cols_mod}.columns (2^24) record{i} = true :="
                )
                lines.append(
                    f"  leftRowCheck_of_fast ({cols_mod}.rowRawFast_eq {j} (by decide)) (by decide +kernel)"
                )
            all_recs = list_expr(f"record{i}" for i in range(len(recs)))
            chk_proofs = ", ".join(f"check{i}" for i in range(len(recs)))
            lines.extend([
                f"def records : List RowData := {all_recs}",
                f"theorem checked : records.all (leftRowCheck {geom_name} {cols_mod}.columns (2^24)) = true := by",
                f"  simp only [records, List.all_cons, {chk_proofs}, List.all_nil, Bool.and_self]",
                "#print axioms checked",
                f"end MertensFullGrid.LeftCert.{rname}",
                "",
            ])
            row_tasks.append((rname, "\n".join(lines), {f"MertensFullGrid.LeftCert.{rname}.checked"}))

        print(f"[Band {band_id} M{p}] Compiling {len(row_tasks)} row modules ({jobs} workers)...", flush=True)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(lambda t: compile_lean(*t), row_tasks))

    # Compute Horner max across all cells in Python for verification
    max_horner = -10**30
    for j in range(cells):
        v = j - center_int
        acc = 0
        for p in reversed(range(TERMS)):
            acc = tdiv(acc * v, n_fft) + horner_refs[p][j]
        if acc > max_horner:
            max_horner = acc
    print(f"[Band {band_id}] FFT complete! Integer Horner max = {max_horner / SCALE:.6f} ({max_horner})", flush=True)
    # Save horner_refs to binary for Lean Horner module generation
    h_buf = bytearray(TERMS * cells * 8)
    S64 = Struct("<q")
    idx = 0
    for p in range(TERMS):
        for j in range(cells):
            S64.pack_into(h_buf, idx * 8, horner_refs[p][j])
            idx += 1
    (band_dir / "horner_refs.bin").write_bytes(h_buf)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--band", type=int, choices=(0, 1, 2, 3, 4), required=True)
    parser.add_argument("--jobs", type=int, default=24)
    parser.add_argument("--dry-run", action="store_true")
    args = parser.parse_args()
    root = args.root.resolve()
    brackets = load_brackets(root)
    amps = get_amps(root, brackets)
    bins_items, sums, _, _ = compute_buckets(args.band, brackets, amps)
    print(f"[Band {args.band}] Buckets computed ({len(brackets)} zeros, {NUM_BINS} bins)", flush=True)
    if args.dry_run:
        return 0
    run_fft_band(root, args.band, sums, args.jobs)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
