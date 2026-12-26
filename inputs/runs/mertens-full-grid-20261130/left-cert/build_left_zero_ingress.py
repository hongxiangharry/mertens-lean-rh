#!/usr/bin/env python3
"""Certify range, midpoint-to-exact drift, and leaf-level midpoint equality for all 2,001,052 left zeros."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "remote"))
from left_stitch import collect_batches

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def bracket_drift_units(lo: int, hi: int) -> int:
    return ((hi - lo) * 65 * 10**12) // (2 * lo) + 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--jobs", type=int, default=16)
    args = parser.parse_args()
    root = args.root.resolve()
    entries = collect_batches(root)
    chunks = [entries[i : i + 15] for i in range(0, len(entries), 15)]
    assert len(chunks) == 31

    out_dir = root / "left-cert" / "ingress"
    src_dir = out_dir / "src"
    lib_dir = out_dir / "lib"
    log_dir = out_dir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / "totals" / "lib"),
        str(root / "left-cert" / "amps" / "lib"),
        str(root / "left-cert" / "mc" / "lib"),
        str(root / "left-cert" / "poisson" / "lib"),
        str(root / "left-cert" / "lib"),
        str(root / "left-amplitude-phase" / "lib"),
        str(root / "left-amplitudes" / "lib"),
        str(root / "left-phase-drift" / "lib"),
        str(root / "left" / "joined"),
        str(root / "left-poisson" / "lib"),
        str(root / "left-analytic" / "lib"),
        str(root / "fft-analytic" / "lib"),
        str(root / "left-screen-horner" / "lib"),
        str(root / "left-dft" / "lib"),
        str(root / "left-linked" / "lib"),
        str(root / "left-screen-grid" / "lib"),
        str(root / "analytic" / "lib"),
        str(root / "zeros" / "000001" / "lib"),
        str(root / "zeta-replay-436"),
        lake_lp,
    ])
    env = dict(os.environ, LEAN_PATH=lean_path)

    def compile_one(name: str, text: str, expected: set[str], force: bool = False):
        src = src_dir / f"{name}.lean"
        olean = lib_dir / f"{name}.olean"
        log = log_dir / f"{name}.log"
        if not force and olean.is_file() and log.is_file():
            txt = log.read_text()
            audits = re.findall(
                r"'(MertensFullGrid\.LeftCert\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
                txt,
            )
            if {t for t, _ in audits} == expected and not any(
                {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
            ):
                return
        src.write_text(text)
        res = None
        for attempt in range(3):
            res = subprocess.run(
                [lean_bin, "-j1", f"--root={src_dir}", "-o", str(olean), str(src)],
                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
            )
            if res.returncode == 0:
                break
            if res.stdout.strip() or attempt == 2:
                break
        log.write_text(res.stdout)
        if res.returncode != 0:
            raise RuntimeError(f"{name} failed (rc={res.returncode}):\n{res.stdout}")
        audits = re.findall(
            r"'(MertensFullGrid\.LeftCert\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
            res.stdout,
        )
        if {t for t, _ in audits} != expected or any(
            {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
        ):
            raise RuntimeError(f"{name} axiom audit failed:\n{res.stdout}")

    amp_cs = 4096
    group_n = 31
    group_size = group_n * amp_cs  # 126976
    total_zeros = 2_001_052
    num_amps = (total_zeros + amp_cs - 1) // amp_cs  # 489
    amp_lens = [min(amp_cs, total_zeros - k * amp_cs) for k in range(num_amps)]
    group_lens = [min(group_size, total_zeros - g * group_size) for g in range(16)]
    assert sum(amp_lens) == total_zeros and sum(group_lens) == total_zeros

    # Collect per-chunk & per-leaf spans
    chunk_totals = []
    chunk_spans = []
    chunk_leaf_spans = []
    z_cursor = 0
    for idx, chunk in enumerate(chunks):
        c_start = z_cursor
        l_spans = []
        d_total = 0
        for tag, _, rows, _, _ in chunk:
            lcnt = len(rows)
            l_spans.append((tag, z_cursor, lcnt))
            z_cursor += lcnt
            d_total += sum(bracket_drift_units(a, b) for a, b in rows)
        chunk_totals.append(d_total)
        chunk_spans.append((c_start, z_cursor - c_start))
        chunk_leaf_spans.append(l_spans)
    assert z_cursor == total_zeros

    # 1) Compile 31 leaf-level midpoint-link chunks in parallel (~20s total!)
    mid_tasks = []
    mid_meta = []
    for idx, (z_start, cnt) in enumerate(chunk_spans):
        z_end = z_start + cnt
        g0 = z_start // group_size
        g1 = (z_end - 1) // group_size
        g_base = g0 * group_size
        k_lo = g0 * group_n
        k_hi = min((g1 + 1) * group_n, num_amps)
        gmods = [f"LeftMCGroup{g:02d}" for g in range(g0, g1 + 1)]
        amods = [f"LeftAmp{k:04d}" for k in range(k_lo, k_hi)]
        cname = f"LeftZeroChunk{idx:02d}"
        mname = f"LeftMidChunk{idx:02d}"
        g_joined = " ++ ".join(f"{gm}.entries" for gm in gmods)
        off_chunk = z_start - g_base
        mid_meta.append((mname, z_start, cnt, g0, g1, off_chunk))

        lines = [
            "module",
            "public import LeftZeroDrift",
            f"public import {cname}",
            *(f"public import {gm}" for gm in gmods),
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{mname}",
            "open MertensZeroReplay MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
        ]
        # Length of each LeftAmp in [k_lo, k_hi) (each is 4096 elements, ~0.02s!)
        for k in range(k_lo, k_hi):
            lines.append(f"private theorem alen_{k:04d} : LeftAmp{k:04d}.entries.length = {amp_lens[k]} := by decide +kernel")
        alens_rw = ", ".join(f"alen_{k:04d}" for k in range(k_lo, k_hi))
        gdefs_rw = ", ".join(f"{gm}.entries" for gm in gmods)

        l_spans = chunk_leaf_spans[idx]
        for tag, lz, lcnt in l_spans:
            lk0 = lz // amp_cs
            lk1 = (lz + lcnt - 1) // amp_cs
            loff_amp = lz - lk0 * amp_cs
            loff_grp = lz - g_base
            sub_a = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in range(lk0, lk1 + 1))
            pre_a = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in range(k_lo, lk0)) or "([] : List (Nat × Pair))"
            post_a = " ++ ".join(f"LeftAmp{k:04d}.entries" for k in range(lk1 + 1, k_hi)) or "([] : List (Nat × Pair))"
            lines.extend([
                f"private theorem leaf_{tag}_raw :",
                f"    {cname}.leaf_{tag}_rows.map (fun r => r.lo + r.hi) = ((({sub_a}).drop {loff_amp}).take {lcnt}).map Prod.fst := by",
                "  decide +kernel",
                f"private theorem leaf_{tag}_mid :",
                f"    {cname}.leaf_{tag}_rows.map (fun r => r.lo + r.hi) = ((({g_joined}).drop {loff_grp}).take {lcnt}).map Prod.fst := by",
                f"  have hsp : ({g_joined}) = ({pre_a}) ++ ({sub_a}) ++ ({post_a}) := by",
                f"    simp only [{gdefs_rw}, List.append_assoc, List.nil_append, List.append_nil]",
                "  rw [hsp]",
                f"  have hpre : ({pre_a}).length + {loff_amp} = {loff_grp} := by",
                f"    simp only [List.length_append, List.length_nil, {alens_rw}]",
                "  rw [← hpre, list_take_drop_sub]",
                f"  · exact leaf_{tag}_raw",
                f"  · simp only [List.length_append, {alens_rw}]; decide",
            ])

        def join_mid(lo: int, hi: int) -> tuple[str, int, int]:
            if lo + 1 == hi:
                tag, lz, lcnt = l_spans[lo]
                return f"leaf_{tag}_mid", lz - g_base, lcnt
            mid = (lo + hi) // 2
            lt, lz, lc = join_mid(lo, mid)
            rt, rz, rc = join_mid(mid, hi)
            assert lz + lc == rz
            c = lc + rc
            btag = f"b{lo}_{hi}"
            lines.append(
                f"private theorem {btag}_mid : {cname}.{btag}_rows.map (fun r => r.lo + r.hi) = ((({g_joined}).drop {lz}).take {c}).map Prod.fst := by"
            )
            lines.append(
                f"  rw [{cname}.{btag}_rows, List.map_append, {lt}, {rt}, ← List.map_append]"
            )
            lines.append(
                f"  simpa only [show {lz} + {lc} = {rz} by decide, show {lc} + {rc} = {c} by decide] using congrArg (List.map Prod.fst) (list_take_drop_append ({g_joined}) {lz} {lc} {rc})"
            )
            return f"{btag}_mid", lz, c

        top_m, lz0, lct = join_mid(0, len(l_spans))
        assert lz0 == off_chunk and lct == cnt
        lines.extend([
            f"theorem mid_eq : {cname}.rows.map (fun r => r.lo + r.hi) = ((({g_joined}).drop {off_chunk}).take {cnt}).map Prod.fst := {top_m}",
            "#print axioms mid_eq",
            f"end MertensFullGrid.LeftCert.{mname}",
            "",
        ])
        mid_tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCert.{mname}.mid_eq"}))

    print(f"[LeftZeroIngress] Compiling {len(mid_tasks)} leaf-level midpoint chunks ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t, force=False), mid_tasks))

    # 2) Root module LeftZeroIngress (uses LeftMCGroup*.entries_length — ZERO decide +kernel on 126k lists!)
    n = len(chunk_totals)
    rlines = [
        "module",
        "public import LeftZeroDrift",
        "public import LeftPoissonTotal",
        "public import LeftMCTotal",
        "public import MertensLeftZeros2001052",
        *(f"public import LeftDriftChunk{i:02d}" for i in range(n)),
        *(f"public import LeftMidChunk{i:02d}" for i in range(n)),
        "@[expose] public section",
        "namespace MertensFullGrid.LeftCert",
        "open MertensZeroReplay MertensFullGrid.LeftCoeff MertensFullGrid.TiltedKernel",
        "open scoped BigOperators",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        "",
    ]

    glens_rw = ", ".join(f"LeftMCGroup{g:02d}.entries_length" for g in range(16))

    for idx, (mname, z_start, cnt, g0, g1, off) in enumerate(mid_meta):
        cname = f"LeftZeroChunk{idx:02d}"
        pre_mods = [f"LeftMCGroup{g:02d}.entries" for g in range(0, g0)]
        mid_mods = [f"LeftMCGroup{g:02d}.entries" for g in range(g0, g1 + 1)]
        post_mods = [f"LeftMCGroup{g:02d}.entries" for g in range(g1 + 1, 16)]
        pre_e = " ++ ".join(pre_mods) if pre_mods else "([] : List (Nat × Pair))"
        mid_e = " ++ ".join(mid_mods)
        post_e = " ++ ".join(post_mods) if post_mods else "([] : List (Nat × Pair))"
        rlines.extend([
            f"private theorem slice_mid_{idx:02d} :",
            f"    {cname}.rows.map (fun r => r.lo + r.hi) = ((LeftMCTotal.entries.drop {z_start}).take {cnt}).map Prod.fst := by",
            f"  have hsplit : LeftMCTotal.entries = ({pre_e}) ++ ({mid_e}) ++ ({post_e}) := by",
            "    simp only [LeftMCTotal.entries, List.append_assoc, List.nil_append, List.append_nil]",
            "  rw [hsplit]",
            f"  have hpre : ({pre_e}).length + {off} = {z_start} := by",
            f"    simp only [List.length_append, List.length_nil, {glens_rw}]",
            "  rw [← hpre, list_take_drop_sub]",
            f"  · exact {mname}.mid_eq",
            f"  · simp only [List.length_append, {glens_rw}]; decide",
        ])

    def join_root(lo: int, hi: int) -> tuple[str, str, str, int, int, int]:
        if lo + 1 == hi:
            z0, cnt = chunk_spans[lo]
            return (
                f"LeftDriftChunk{lo:02d}.chunk_in_range",
                f"LeftDriftChunk{lo:02d}.chunk_drift_units",
                f"slice_mid_{lo:02d}",
                chunk_totals[lo],
                z0,
                cnt,
            )
        mid = (lo + hi) // 2
        lr, ld, lm, ls, lz, lc = join_root(lo, mid)
        rr, rd, rm, rs, rz, rc = join_root(mid, hi)
        assert lz + lc == rz
        s = ls + rs
        c = lc + rc
        btag = f"b{lo}_{hi}"
        rlines.append(
            f"private theorem {btag}_range : MertensLeftZeros2001052.{btag}_rows.all bracketInRange = true := by"
        )
        rlines.append(
            f"  simp only [MertensLeftZeros2001052.{btag}_rows, List.all_append, {lr}, {rr}, Bool.and_self]"
        )
        rlines.append(
            f"private theorem {btag}_drift : (MertensLeftZeros2001052.{btag}_rows.map bracketDriftUnits).sum = {s} := by"
        )
        rlines.append(
            f"  simp only [MertensLeftZeros2001052.{btag}_rows, List.map_append, List.sum_append, {ld}, {rd}]"
        )
        rlines.append(
            f"private theorem {btag}_mid : MertensLeftZeros2001052.{btag}_rows.map (fun r => r.lo + r.hi) = ((LeftMCTotal.entries.drop {lz}).take {c}).map Prod.fst := by"
        )
        rlines.append(
            f"  rw [MertensLeftZeros2001052.{btag}_rows, List.map_append, {lm}, {rm}, ← List.map_append]"
        )
        rlines.append(
            f"  simpa only [show {lz} + {lc} = {rz} by decide, show {lc} + {rc} = {c} by decide] using congrArg (List.map Prod.fst) (list_take_drop_append LeftMCTotal.entries {lz} {lc} {rc})"
        )
        return f"{btag}_range", f"{btag}_drift", f"{btag}_mid", s, lz, c

    top_r, top_d, top_m, total_drift, z0, total_c = join_root(0, n)
    assert z0 == 0 and total_c == total_zeros
    print(f"[LeftZeroIngress] total_drift_units = {total_drift} ({total_drift / 1e12:.9f}). Compiling LeftZeroIngress...", flush=True)
    rlines.extend([
        f"theorem all_left_zeros_in_range : MertensLeftZeros2001052.rows.all bracketInRange = true := {top_r}",
        f"theorem total_left_drift_units : (MertensLeftZeros2001052.rows.map bracketDriftUnits).sum = {total_drift} := {top_d}",
        "theorem left_midpoints_eq_mc_gcodes :",
        "    MertensLeftZeros2001052.rows.map (fun r => r.lo + r.hi) = LeftMCTotal.entries.map Prod.fst := by",
        f"  have h := {top_m}",
        "  rw [List.drop_zero, ← LeftMCTotal.entries_length, List.take_length] at h",
        "  exact h",
        "#print axioms all_left_zeros_in_range",
        "#print axioms total_left_drift_units",
        "#print axioms left_midpoints_eq_mc_gcodes",
        "end MertensFullGrid.LeftCert",
        "",
    ])
    compile_one(
        "LeftZeroIngress",
        "\n".join(rlines),
        {
            "MertensFullGrid.LeftCert.all_left_zeros_in_range",
            "MertensFullGrid.LeftCert.total_left_drift_units",
            "MertensFullGrid.LeftCert.left_midpoints_eq_mc_gcodes",
        },
        force=True,
    )
    print("[LeftZeroIngress] DONE!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
