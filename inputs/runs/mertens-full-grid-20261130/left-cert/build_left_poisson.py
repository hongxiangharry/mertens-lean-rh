#!/usr/bin/env python3
"""Compute and formally certify the 2,001,052-zero Poisson mass (covering H <= 500)."""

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


def poisson_pair_units(hi: int) -> int:
    return (4 * 100_000_000**2 * 10**15) // (100_000_000**2 + 4 * hi * hi)


def render_chunk_poisson(idx: int, chunk: list) -> tuple[str, int]:
    cname = f"LeftZeroChunk{idx:02d}"
    pname = f"LeftPoissonChunk{idx:02d}"
    lines = [
        "module",
        "public import LeftScreenCoverage",
        f"public import {cname}",
        "@[expose] public section",
        f"namespace MertensFullGrid.LeftCert.{pname}",
        f"open MertensZeroReplay MertensFullGrid.LeftCert",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 4000000",
        "",
    ]
    leaf_sums = []
    for tag, _, rows, _, _ in chunk:
        lsum = sum(poisson_pair_units(b) for _, b in rows)
        leaf_sums.append((tag, lsum))
        lines.extend([
            f"private theorem leaf_{tag}_sum : ({cname}.leaf_{tag}_rows.map poissonPairUnits).sum = {lsum} := by decide +kernel",
            "",
        ])

    def join(lo: int, hi: int) -> tuple[str, int]:
        if lo + 1 == hi:
            tag, s = leaf_sums[lo]
            return f"leaf_{tag}_sum", s
        mid = (lo + hi) // 2
        lt, ls = join(lo, mid)
        rt, rs = join(mid, hi)
        s = ls + rs
        btag = f"b{lo}_{hi}"
        lines.append(
            f"private theorem {btag}_sum : ({cname}.{btag}_rows.map poissonPairUnits).sum = {s} := by"
        )
        lines.append(
            f"  simp only [{cname}.{btag}_rows, List.map_append, List.sum_append, {lt}, {rt}]"
        )
        return f"{btag}_sum", s

    top_thm, total = join(0, len(chunk))
    lines.extend([
        f"theorem chunk_poisson_units : ({cname}.rows.map poissonPairUnits).sum = {total} :=",
        f"  {top_thm}",
        "#print axioms chunk_poisson_units",
        f"end MertensFullGrid.LeftCert.{pname}",
        "",
    ])
    return "\n".join(lines), total


def render_total_poisson(chunk_totals: list[int]) -> tuple[str, int]:
    n = len(chunk_totals)
    lines = [
        "module",
        "public import ScreenEuler",
        "public import LeftScreenCoverage",
        "public import MertensLeftZeros2001052",
        *(f"public import LeftPoissonChunk{i:02d}" for i in range(n)),
        "@[expose] public section",
        "",
        "namespace MertensFullGrid.LeftCert",
        "open MertensZeroReplay MertensFullGrid.TiltedKernel",
        "open scoped BigOperators",
        "set_option maxHeartbeats 4000000",
        "",
    ]

    def join(lo: int, hi: int) -> tuple[str, int]:
        if lo + 1 == hi:
            return f"LeftPoissonChunk{lo:02d}.chunk_poisson_units", chunk_totals[lo]
        mid = (lo + hi) // 2
        lt, ls = join(lo, mid)
        rt, rs = join(mid, hi)
        s = ls + rs
        btag = f"b{lo}_{hi}"
        lines.append(
            f"private theorem {btag}_poisson : (MertensLeftZeros2001052.{btag}_rows.map poissonPairUnits).sum = {s} := by"
        )
        lines.append(
            f"  simp only [MertensLeftZeros2001052.{btag}_rows, List.map_append, List.sum_append, {lt}, {rt}]"
        )
        return f"{btag}_poisson", s

    top_thm, total = join(0, n)
    assert total >= 23093860000000, f"Unexpectedly small Poisson sum: {total}"
    lines.extend([
        "",
        f"theorem total_poisson_units : (MertensLeftZeros2001052.rows.map poissonPairUnits).sum = {total} :=",
        f"  {top_thm}",
        "",
        "theorem left_poisson_mass :",
        "    (0.02309386 : ℝ) ≤ ∑ i : Fin MertensLeftZeros2001052.rows.length,",
        "      1 / (1 / 4 + (MertensLeftZeros2001052.certified.ordinate i) ^ 2) := by",
        "  have hb := poisson_pair_budget MertensLeftZeros2001052.certified",
        "    (fun i => (MertensLeftZeros2001052.certified.ordinate_pos i).le)",
        "  rw [total_poisson_units] at hb",
        "  refine le_trans ?_ hb",
        "  norm_num",
        "",
        "theorem left_screen_covered_through_500 (hRH : RiemannHypothesis)",
        "    (z : ButheExactPrimitive.XiZero) (hz : |z.val.im| ≤ 500) :",
        "    (∃ sign i, signedOrdinate' MertensLeftZeros2001052.certified sign i = z) ∧",
        "    analyticOrderNatAt Complex.riemannXi z.val = 1 :=",
        "  screen_covered_through_500 hRH",
        "    (MertensGamma.gamma_bounds.2.trans (by norm_num))",
        "    MertensLeftZeros2001052.certified left_poisson_mass z hz",
        "",
        "#print axioms total_poisson_units",
        "#print axioms left_poisson_mass",
        "#print axioms left_screen_covered_through_500",
        "end MertensFullGrid.LeftCert",
        "",
    ])
    return "\n".join(lines), total


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--jobs", type=int, default=16)
    args = parser.parse_args()
    root = args.root.resolve()
    entries = collect_batches(root)
    chunks = [entries[i : i + 15] for i in range(0, len(entries), 15)]
    assert len(chunks) == 31

    out_dir = root / "left-cert" / "poisson"
    src_dir = out_dir / "src"
    lib_dir = out_dir / "lib"
    log_dir = out_dir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / "lib"),
        str(root / "left" / "joined"),
        str(root / "left-poisson" / "lib"),
        str(root / "left-analytic" / "lib"),
        str(root / "left-screen-horner" / "lib"),
        str(root / "left-dft" / "lib"),
        str(root / "left-linked" / "lib"),
        str(root / "analytic" / "lib"),
        str(root / "zeros" / "000001" / "lib"),
        str(root / "zeta-replay-436"),
        lake_lp,
    ])
    env = dict(os.environ, LEAN_PATH=lean_path)

    def compile_one(name: str, text: str, expected: set[str]):
        src = src_dir / f"{name}.lean"
        olean = lib_dir / f"{name}.olean"
        log = log_dir / f"{name}.log"
        if olean.is_file() and log.is_file():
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
        res = subprocess.run(
            [lean_bin, "-j1", f"--root={src_dir}", "-o", str(olean), str(src)],
            env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )
        log.write_text(res.stdout)
        if res.returncode != 0:
            raise RuntimeError(f"{name} failed:\n{res.stdout}")
        audits = re.findall(
            r"'(MertensFullGrid\.LeftCert\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
            res.stdout,
        )
        if {t for t, _ in audits} != expected or any(
            {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
        ):
            raise RuntimeError(f"{name} axiom audit failed:\n{res.stdout}")

    tasks = []
    totals = []
    for idx, ch in enumerate(chunks):
        text, total = render_chunk_poisson(idx, ch)
        totals.append(total)
        pname = f"LeftPoissonChunk{idx:02d}"
        tasks.append((pname, text, {f"MertensFullGrid.LeftCert.{pname}.chunk_poisson_units"}))

    print(f"Compiling 31 LeftPoissonChunk modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), tasks))

    tot_text, tot_sum = render_total_poisson(totals)
    print(f"Total Poisson pair units = {tot_sum} ({tot_sum / 1e15:.10f}). Compiling LeftPoissonTotal...", flush=True)
    compile_one(
        "LeftPoissonTotal",
        tot_text,
        {
            "MertensFullGrid.LeftCert.total_poisson_units",
            "MertensFullGrid.LeftCert.left_poisson_mass",
            "MertensFullGrid.LeftCert.left_screen_covered_through_500",
        },
    )
    print("LeftPoissonTotal OK!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
