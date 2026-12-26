#!/usr/bin/env python3
"""Build 2-level tree totals LeftAmpTotal and LeftMCTotal from LeftAmp0000..0488 and LeftMC0000..0488."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from replay_left_band import DENOM, get_amps, load_brackets
from math import isqrt

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    root = args.root.resolve()
    brackets = load_brackets(root)
    amps = get_amps(root, brackets)
    assert len(brackets) == len(amps) == 2_001_052

    tdir = root / "left-cert" / "totals"
    src_dir = tdir / "src"
    lib_dir = tdir / "lib"
    log_dir = tdir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / "amps" / "lib"),
        str(root / "left-cert" / "mc" / "lib"),
        str(root / "left-cert" / "lib"),
        str(root / "left-analytic" / "lib"),
        str(root / "fft-analytic" / "lib"),
        str(root / "left-screen-horner" / "lib"),
        str(root / "left-dft" / "lib"),
        str(root / "left-linked" / "lib"),
        str(root / "left-screen-grid" / "lib"),
        str(root / "analytic" / "lib"),
        lake_lp,
    ])
    env = dict(os.environ, LEAN_PATH=lean_path)

    def compile_one(name: str, text: str, expected: set[str]):
        src = src_dir / f"{name}.lean"
        olean = lib_dir / f"{name}.olean"
        log = log_dir / f"{name}.log"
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
            r"'(MertensFullGrid\.LeftCoeff\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
            res.stdout,
        )
        if {t for t, _ in audits} != expected or any(
            {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
        ):
            raise RuntimeError(f"{name} axiom audit failed:\n{res.stdout}")

    # Compute per-chunk stats (489 chunks of 4096)
    cs = 4096
    denom2 = DENOM * DENOM
    chunks = []
    for idx, start in enumerate(range(0, len(brackets), cs)):
        end = min(start + cs, len(brackets))
        rs = [isqrt(re_i * re_i + im_i * im_i) + 1 for re_i, im_i in amps[start:end]]
        gcodes = [brackets[i][0] + brackets[i][1] for i in range(start, end)]
        chunks.append((idx, end - start, sum(rs), sum((g * g * r) // denom2 + 1 for g, r in _zip_strict(gcodes, rs))))

    # 16 group modules (each ~31 chunks)
    group_size = 31
    group_tasks = []
    group_meta = []
    for g_idx, g_start in enumerate(range(0, len(chunks), group_size)):
        sub = chunks[g_start : g_start + group_size]
        gname = f"LeftMCGroup{g_idx:02d}"
        g_len = sum(c[1] for c in sub)
        g_mass = sum(c[2] for c in sub)
        g_curv = sum(c[3] for c in sub)
        group_meta.append((gname, g_len, g_mass, g_curv))

        amp_mods = [f"LeftAmp{c[0]:04d}" for c in sub]
        mc_mods = [f"LeftMC{c[0]:04d}" for c in sub]
        entries_expr = " ++ ".join(f"{m}.entries" for m in amp_mods)
        rs_expr = " ++ ".join(f"{m}.rs" for m in mc_mods)
        amp_chks = ", ".join(f"{m}.checked" for m in amp_mods)
        mc_lens = ", ".join(f"{m}.len_eq" for m in mc_mods)
        mc_guards = ", ".join(f"{m}.guard_ok" for m in mc_mods)
        mc_masses = ", ".join(f"{m}.mass_eq" for m in mc_mods)
        mc_curvs = ", ".join(f"{m}.curv_eq" for m in mc_mods)

        # Build proof for zip_append using List.zip_append when lengths match
        amp_len_defs = [
            f"private theorem alen_{c[0]:04d} : LeftAmp{c[0]:04d}.entries.length = {c[1]} := by decide +kernel"
            for c in sub
        ]
        amp_lens = ", ".join(f"alen_{c[0]:04d}" for c in sub)
        mc_lens_symm = ", ".join(f"{m}.len_eq.symm" for m in mc_mods)
        lines = [
            "module",
            "public import LeftMassCurv",
            *(f"public import {m}" for m in amp_mods),
            *(f"public import {m}" for m in mc_mods),
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{gname}",
            "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            f"def entries : List (Nat × Pair) := {entries_expr}",
            f"def rs : List Nat := {rs_expr}",
            *amp_len_defs,
            f"theorem entries_length : entries.length = {g_len} := by",
            f"  simp only [entries, List.length_append, {amp_lens}]",
            f"theorem amp_checked : entries.all (fun (g, amp) => ampPolyFast g == amp) = true := by",
            f"  simp only [entries, List.all_append, {amp_chks}, Bool.and_self]",
            f"theorem len_eq : rs.length = entries.length := by",
            f"  simp only [rs, entries, List.length_append, {mc_lens}]",
            f"theorem mass_eq : rs.sum = {g_mass} := by",
            f"  simp only [rs, List.sum_append, {mc_masses}]",
            f"theorem guard_ok : (List.zip entries rs).all (fun ((g, amp), r) => normUpperGuard g amp r) = true := by",
            f"  simp only [entries, rs, List.zip_append, List.length_append, {mc_lens_symm}, List.all_append, {mc_guards}, Bool.and_self]",
            f"theorem curv_eq : ((List.zip entries rs).map (fun ((g, _), r) => curvTerm g r)).sum = {g_curv} := by",
            f"  simp only [entries, rs, List.zip_append, List.length_append, {mc_lens_symm}, List.map_append, List.sum_append, {mc_curvs}]",
            "#print axioms entries_length",
            "#print axioms amp_checked",
            "#print axioms len_eq",
            "#print axioms mass_eq",
            "#print axioms guard_ok",
            "#print axioms curv_eq",
            f"end MertensFullGrid.LeftCoeff.{gname}",
            "",
        ]
        exp = {
            f"MertensFullGrid.LeftCoeff.{gname}.entries_length",
            f"MertensFullGrid.LeftCoeff.{gname}.amp_checked",
            f"MertensFullGrid.LeftCoeff.{gname}.len_eq",
            f"MertensFullGrid.LeftCoeff.{gname}.mass_eq",
            f"MertensFullGrid.LeftCoeff.{gname}.guard_ok",
            f"MertensFullGrid.LeftCoeff.{gname}.curv_eq",
        }
        group_tasks.append((gname, "\n".join(lines), exp))

    print(f"[LeftMCTotal] Compiling {len(group_tasks)} group modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), group_tasks))

    # Root module LeftMCTotal
    total_mass = sum(g[2] for g in group_meta)
    total_curv = sum(g[3] for g in group_meta)
    gnames = [g[0] for g in group_meta]
    entries_expr = " ++ ".join(f"{g}.entries" for g in gnames)
    rs_expr = " ++ ".join(f"{g}.rs" for g in gnames)
    amp_chks = ", ".join(f"{g}.amp_checked" for g in gnames)
    mc_lens = ", ".join(f"{g}.len_eq" for g in gnames)
    mc_guards = ", ".join(f"{g}.guard_ok" for g in gnames)
    mc_masses = ", ".join(f"{g}.mass_eq" for g in gnames)
    mc_curvs = ", ".join(f"{g}.curv_eq" for g in gnames)

    g_elens = ", ".join(f"{g}.entries_length" for g in gnames)
    mc_lens_symm = ", ".join(f"{g}.len_eq.symm" for g in gnames)
    root_lines = [
        "module",
        "public import LeftMassCurv",
        *(f"public import {g}" for g in gnames),
        "@[expose] public section",
        "namespace MertensFullGrid.LeftCoeff.LeftMCTotal",
        "open MertensFullGrid.LeftCoeff",
        "set_option maxRecDepth 200000",
        "set_option maxHeartbeats 0",
        f"def entries : List (Nat × Pair) := {entries_expr}",
        f"def rs : List Nat := {rs_expr}",
        "theorem entries_length : entries.length = 2001052 := by",
        f"  simp only [entries, List.length_append, {g_elens}]",
        "theorem amp_checked : entries.all (fun (g, amp) => ampPolyFast g == amp) = true := by",
        f"  simp only [entries, List.all_append, {amp_chks}, Bool.and_self]",
        "theorem len_eq : rs.length = entries.length := by",
        f"  simp only [rs, entries, List.length_append, {mc_lens}]",
        f"theorem mass_eq : rs.sum = {total_mass} := by",
        f"  simp only [rs, List.sum_append, {mc_masses}]",
        "theorem guard_ok : (List.zip entries rs).all (fun ((g, amp), r) => normUpperGuard g amp r) = true := by",
        f"  simp only [entries, rs, List.zip_append, List.length_append, {mc_lens_symm}, List.all_append, {mc_guards}, Bool.and_self]",
        f"theorem curv_eq : ((List.zip entries rs).map (fun ((g, _), r) => curvTerm g r)).sum = {total_curv} := by",
        f"  simp only [entries, rs, List.zip_append, List.length_append, {mc_lens_symm}, List.map_append, List.sum_append, {mc_curvs}]",
        "#print axioms entries_length",
        "#print axioms amp_checked",
        "#print axioms len_eq",
        "#print axioms mass_eq",
        "#print axioms guard_ok",
        "#print axioms curv_eq",
        "end MertensFullGrid.LeftCoeff.LeftMCTotal",
        "",
    ]
    root_exp = {
        "MertensFullGrid.LeftCoeff.LeftMCTotal.entries_length",
        "MertensFullGrid.LeftCoeff.LeftMCTotal.amp_checked",
        "MertensFullGrid.LeftCoeff.LeftMCTotal.len_eq",
        "MertensFullGrid.LeftCoeff.LeftMCTotal.mass_eq",
        "MertensFullGrid.LeftCoeff.LeftMCTotal.guard_ok",
        "MertensFullGrid.LeftCoeff.LeftMCTotal.curv_eq",
    }
    print("[LeftMCTotal] Compiling root module LeftMCTotal...", flush=True)
    compile_one("LeftMCTotal", "\n".join(root_lines), root_exp)
    print("[LeftMCTotal] DONE!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
