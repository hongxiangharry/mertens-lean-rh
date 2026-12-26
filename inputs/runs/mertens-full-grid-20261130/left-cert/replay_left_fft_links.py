#!/usr/bin/env python3
"""Verify that each band's FFT column inputs B{b}M{p}Columns.columns unpack to the exact bucket witnesses."""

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
from replay_left_band import BANDS, NUM_BINS, TERMS

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--band", type=int, choices=(0, 1, 2, 3, 4), required=True)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--bins-per-mod", type=int, default=512)
    args = parser.parse_args()
    root = args.root.resolve()
    band_id = args.band
    _, _, lv, _, _, _ = BANDS[band_id]
    width = 1 << lv
    bpm = args.bins_per_mod
    assert width % bpm == 0
    per_row = width // bpm
    num_bucket_mods = (NUM_BINS + bpm - 1) // bpm  # 353
    num_nonzero_rows = (NUM_BINS + width - 1) // width  # 177 for width=1024, 89 for width=2048

    ldir = root / "left-cert" / f"band{band_id}" / "fft-links"
    src_dir = ldir / "src"
    lib_dir = ldir / "lib"
    log_dir = ldir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / f"band{band_id}" / "lib"),
        str(root / "left-cert" / f"band{band_id}" / "buckets" / "lib"),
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
    for p in range(TERMS):
        cols_mod = f"B{band_id}M{p}Columns"
        # 1) Zero-tail check for y >= num_nonzero_rows
        zname = f"B{band_id}M{p}InZero"
        zlines = [
            "module",
            "public import LeftLinkBasics",
            f"public import {cols_mod}",
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{zname}",
            "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert MertensFullGrid.Fast",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            f"theorem tail_zero : {cols_mod}.columns.all (fun c => (c.input.drop {num_nonzero_rows}).all (fun w => Fast.unpack w == (0, 0))) = true := by decide +kernel",
            "#print axioms tail_zero",
            f"end MertensFullGrid.LeftCoeff.{zname}",
            "",
        ]
        tasks.append((zname, "\n".join(zlines), {f"MertensFullGrid.LeftCoeff.{zname}.tail_zero"}))

        # 2) Nonzero rows in batches of 8
        row_batch = 8
        for y_start in range(0, num_nonzero_rows, row_batch):
            y_end = min(y_start + row_batch, num_nonzero_rows)
            mname = f"B{band_id}M{p}InLink{y_start:03d}"
            bmods = set()
            row_exprs = []
            for y in range(y_start, y_end):
                parts = []
                row_len = 0
                for s in range(per_row):
                    b_idx = y * per_row + s
                    if b_idx < num_bucket_mods:
                        bm = f"B{band_id}Bucket{b_idx:04d}"
                        bmods.add(bm)
                        parts.append(f"bucketWitnesses {p} {bm}.bins")
                        row_len += min(bpm, NUM_BINS - b_idx * bpm)
                if row_len < width:
                    parts.append(f"List.replicate {width - row_len} ((0, 0) : Pair)")
                row_exprs.append((y, " ++ ".join(parts)))
            lines = [
                "module",
                "public import LeftLinkBasics",
                f"public import {cols_mod}",
                *(f"public import {bm}" for bm in sorted(bmods)),
                "@[expose] public section",
                f"namespace MertensFullGrid.LeftCoeff.{mname}",
                "open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert MertensFullGrid.Fast",
                "set_option maxRecDepth 200000",
                "set_option maxHeartbeats 0",
            ]
            exp = set()
            for k, (y, rhs) in enumerate(row_exprs):
                lines.append(
                    f"theorem row{k}_eq : ({cols_mod}.columns.map (fun c => Fast.unpack (c.input.getD {y} 0))) = {rhs} := by decide +kernel"
                )
                lines.append(f"#print axioms row{k}_eq")
                exp.add(f"MertensFullGrid.LeftCoeff.{mname}.row{k}_eq")
            lines.extend([f"end MertensFullGrid.LeftCoeff.{mname}", ""])
            tasks.append((mname, "\n".join(lines), exp))

    print(f"[Band {band_id} FFTLink] Compiling {len(tasks)} modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), tasks))
    print(f"[Band {band_id} FFTLink] All {len(tasks)} modules OK!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
