#!/usr/bin/env python3
"""Generate and replay per-chunk amplitude norm, mass, and curvature checks against LeftAmp0000..0488."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from math import isqrt
import os
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from replay_left_band import DENOM, get_amps, load_brackets

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("--chunk-size", type=int, default=4096)
    args = parser.parse_args()
    root = args.root.resolve()
    brackets = load_brackets(root)
    amps = get_amps(root, brackets)
    assert len(brackets) == len(amps) == 2_001_052

    mc_dir = root / "left-cert" / "mc"
    src_dir = mc_dir / "src"
    lib_dir = mc_dir / "lib"
    log_dir = mc_dir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / "amps" / "lib"),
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
        if olean.is_file() and log.is_file():
            txt = log.read_text()
            audits = re.findall(
                r"'(MertensFullGrid\.LeftCoeff\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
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
            r"'(MertensFullGrid\.LeftCoeff\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
            res.stdout,
        )
        if {t for t, _ in audits} != expected or any(
            {a.strip() for a in ax.split(",")} - ALLOWED_AXIOMS for _, ax in audits if ax
        ):
            raise RuntimeError(f"{name} axiom audit failed:\n{res.stdout}")

    tasks = []
    cs = args.chunk_size
    denom2 = DENOM * DENOM
    total_mass = 0
    total_curv = 0
    for idx, start in enumerate(range(0, len(brackets), cs)):
        end = min(start + cs, len(brackets))
        amp_mod = f"LeftAmp{idx:04d}"
        mname = f"LeftMC{idx:04d}"
        rs = [isqrt(re_i * re_i + im_i * im_i) + 1 for re_i, im_i in amps[start:end]]
        gcodes = [brackets[i][0] + brackets[i][1] for i in range(start, end)]
        chunk_mass = sum(rs)
        chunk_curv = sum((g * g * r) // denom2 + 1 for g, r in _zip_strict(gcodes, rs))
        total_mass += chunk_mass
        total_curv += chunk_curv

        lines = [
            "module",
            "public import LeftMassCurv",
            f"public import {amp_mod}",
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{mname}",
            "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            f"def rs : List Nat := [{', '.join(str(r) for r in rs)}]",
            f"theorem len_eq : rs.length = {amp_mod}.entries.length := by decide +kernel",
            f"theorem guard_ok : (List.zip {amp_mod}.entries rs).all (fun ((g, amp), r) => normUpperGuard g amp r) = true := by decide +kernel",
            f"theorem mass_eq : rs.sum = {chunk_mass} := by decide +kernel",
            f"theorem curv_eq : ((List.zip {amp_mod}.entries rs).map (fun ((g, _), r) => curvTerm g r)).sum = {chunk_curv} := by decide +kernel",
            "#print axioms len_eq",
            "#print axioms guard_ok",
            "#print axioms mass_eq",
            "#print axioms curv_eq",
            f"end MertensFullGrid.LeftCoeff.{mname}",
            "",
        ]
        exp = {
            f"MertensFullGrid.LeftCoeff.{mname}.len_eq",
            f"MertensFullGrid.LeftCoeff.{mname}.guard_ok",
            f"MertensFullGrid.LeftCoeff.{mname}.mass_eq",
            f"MertensFullGrid.LeftCoeff.{mname}.curv_eq",
        }
        tasks.append((mname, "\n".join(lines), exp))

    print(f"[LeftMC] total_mass={total_mass} ({total_mass / (1 << 60):.6f}), total_curv={total_curv} ({total_curv / (1 << 60):.6e})", flush=True)
    print(f"[LeftMC] Compiling {len(tasks)} modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), tasks))
    print(f"[LeftMC] All {len(tasks)} modules OK!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
