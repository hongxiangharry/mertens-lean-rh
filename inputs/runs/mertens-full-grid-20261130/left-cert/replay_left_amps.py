#!/usr/bin/env python3
"""One-time Lean kernel verification of all 2,001,052 ampPoly witnesses."""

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
from replay_left_band import get_amps, load_brackets

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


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

    amp_dir = root / "left-cert" / "amps"
    src_dir = amp_dir / "src"
    lib_dir = amp_dir / "lib"
    log_dir = amp_dir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([str(lib_dir), str(root / "left-cert" / "lib"), lake_lp])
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
    for idx, start in enumerate(range(0, len(brackets), cs)):
        end = min(start + cs, len(brackets))
        mname = f"LeftAmp{idx:04d}"
        lines = [
            "module",
            "public import LeftCoeffFast",
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{mname}",
            "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
        ]
        pnames = []
        pchecks = []
        for p_idx, p_start in enumerate(range(start, end, 256)):
            p_end = min(p_start + 256, end)
            items = ", ".join(
                f"({brackets[i][0] + brackets[i][1]}, ({amps[i][0]}, {amps[i][1]}))"
                for i in range(p_start, p_end)
            )
            pn = f"p{p_idx}"
            cn = f"c{p_idx}"
            pnames.append(pn)
            pchecks.append(cn)
            lines.append(f"def {pn} : List (Nat × Pair) := [{items}]")
            lines.append(
                f"private theorem {cn} : {pn}.all (fun (g, amp) => ampPolyFast g == amp) = true := by decide +kernel"
            )
        lines.extend([
            f"def entries : List (Nat × Pair) := [{', '.join(pnames)}].flatten",
            f"theorem checked : entries.all (fun (g, amp) => ampPolyFast g == amp) = true := by",
            f"  simp only [entries, List.all_flatten, List.all_cons, List.all_nil, {', '.join(pchecks)}, Bool.and_self]",
            f"#print axioms checked",
            f"end MertensFullGrid.LeftCoeff.{mname}",
            "",
        ])
        tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCoeff.{mname}.checked"}))

    print(f"[LeftAmp] Compiling {len(tasks)} modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), tasks))
    print(f"[LeftAmp] All {len(tasks)} modules OK!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
