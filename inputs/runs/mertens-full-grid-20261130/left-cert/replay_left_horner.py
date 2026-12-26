#!/usr/bin/env python3
"""Generate and replay per-row integer Horner upper-bound modules for a completed FFT band."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
import pathlib
import re
from struct import Struct
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from replay_left_band import BANDS, SCALE, TERMS, tdiv

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--band", type=int, choices=(0, 1, 2, 3, 4), required=True)
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("--lo-cell", type=int, default=0)
    parser.add_argument("--hi-cell", type=int, default=None)
    parser.add_argument("--tag", type=str, default="")
    args = parser.parse_args()
    root = args.root.resolve()
    band_id = args.band
    _, _, lv, _, center_int, cells = BANDS[band_id]
    lo_cell = args.lo_cell
    hi_cell = cells if args.hi_cell is None else args.hi_cell
    width = 1 << lv
    n_fft = width * width
    num_rows_needed = width
    row_stride = 8

    band_dir = root / "left-cert" / f"band{band_id}"
    refs_bin = band_dir / "horner_refs.bin"
    if not refs_bin.is_file():
        raise FileNotFoundError(f"Missing {refs_bin}; finish FFT replay first")
    S64 = Struct("<q")
    raw = refs_bin.read_bytes()
    assert len(raw) == TERMS * cells * 8
    horner_refs = [
        [S64.unpack_from(raw, (p * cells + j) * 8)[0] for j in range(cells)]
        for p in range(TERMS)
    ]

    max_horner = -10**30
    max_j = -1
    for j in range(lo_cell, hi_cell):
        v = j - center_int
        acc = 0
        for p in reversed(range(TERMS)):
            acc = tdiv(acc * v, n_fft) + horner_refs[p][j]
        if acc > max_horner:
            max_horner = acc
            max_j = j
    cap = max_horner
    print(f"[Band {band_id} Horner{args.tag}] [{lo_cell}, {hi_cell}) cap = {cap} ({cap / SCALE:.6f}) at j={max_j}", flush=True)

    src_dir = band_dir / "src"
    lib_dir = band_dir / "lib"
    log_dir = band_dir / "logs"
    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / "lib"),
        str(root / "fft-analytic" / "lib"),
        str(root / "left-screen-horner" / "lib"),
        str(root / "left-dft" / "lib"),
        str(root / "left-linked" / "lib"),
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

    tasks = []
    for r_start in range(0, num_rows_needed, row_stride):
        r_end = min(r_start + row_stride, num_rows_needed)
        hname = f"B{band_id}Horner{args.tag}{r_start:04d}"
        row_mods = [f"B{band_id}M{p}Row{r_start:04d}" for p in range(TERMS)]
        lines = [
            "module",
            "public import LeftHornerCheck",
            *(f"public import {m}" for m in row_mods),
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCert.{hname}",
            "open MertensFullGrid.LeftCert",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
        ]
        exp = set()
        for k in range(r_end - r_start):
            j = r_start + k
            refs_args = " ".join(f"{m}.record{k}.reference" for m in row_mods)
            lines.append(
                f"theorem check{k} : checkRowHorner {width} {n_fft} {center_int} {lo_cell} {hi_cell} ({cap}) {j} {refs_args} = true := by decide +kernel"
            )
            lines.append(f"#print axioms check{k}")
            exp.add(f"MertensFullGrid.LeftCert.{hname}.check{k}")
        lines.extend([f"end MertensFullGrid.LeftCert.{hname}", ""])
        tasks.append((hname, "\n".join(lines), exp))

    print(f"[Band {band_id} Horner] Compiling {len(tasks)} modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), tasks))
    print(f"[Band {band_id} Horner] All {len(tasks)} modules OK!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
