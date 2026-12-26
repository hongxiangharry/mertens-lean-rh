#!/usr/bin/env python3
"""Verify that each band's 353 bucket modules contain the exact (gammaCode, amp) pairs from LeftAmp0000..0488."""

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
from replay_left_band import NUM_BINS, compute_buckets, get_amps, load_brackets

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--band", type=int, choices=(0, 1, 2, 3, 4), required=True)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--bins-per-mod", type=int, default=512)
    parser.add_argument("--amp-chunk-size", type=int, default=4096)
    args = parser.parse_args()
    root = args.root.resolve()
    band_id = args.band
    brackets = load_brackets(root)
    amps = get_amps(root, brackets)
    bins_items, _, _, _ = compute_buckets(band_id, brackets, amps)

    ldir = root / "left-cert" / f"band{band_id}" / "links"
    src_dir = ldir / "src"
    lib_dir = ldir / "lib"
    log_dir = ldir / "logs"
    for d in (src_dir, lib_dir, log_dir):
        d.mkdir(parents=True, exist_ok=True)

    lean_bin = os.environ.get("LEAN_BIN", "lean")
    lake_lp = (root / "left-cert" / "lake_lean_path.txt").read_text().strip()
    lean_path = ":".join([
        str(lib_dir),
        str(root / "left-cert" / f"band{band_id}" / "buckets" / "lib"),
        str(root / "left-cert" / "amps" / "lib"),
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
    bpm = args.bins_per_mod
    acs = args.amp_chunk_size
    z_cursor = 0
    for idx, b_start in enumerate(range(0, NUM_BINS, bpm)):
        b_end = min(b_start + bpm, NUM_BINS)
        cnt = sum(len(bins_items[m]) for m in range(b_start, b_end))
        z_start = z_cursor
        z_end = z_cursor + cnt
        z_cursor = z_end

        b_mod = f"B{band_id}Bucket{idx:04d}"
        mname = f"B{band_id}AmpLink{idx:04d}"
        if cnt == 0:
            amp_mods = []
            rhs = "[]"
        else:
            k0 = z_start // acs
            k1 = (z_end - 1) // acs
            amp_mods = [f"LeftAmp{k:04d}" for k in range(k0, k1 + 1)]
            off = z_start - k0 * acs
            joined = " ++ ".join(f"{am}.entries" for am in amp_mods)
            rhs = f"(({joined}).drop {off}).take {cnt}"

        lines = [
            "module",
            "public import LeftLinkBasics",
            f"public import {b_mod}",
            *(f"public import {am}" for am in amp_mods),
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{mname}",
            "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            f"theorem amp_eq : bucketAmpPairs {b_mod}.bins = {rhs} := by decide +kernel",
            "#print axioms amp_eq",
            f"end MertensFullGrid.LeftCoeff.{mname}",
            "",
        ]
        tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCoeff.{mname}.amp_eq"}))

    assert z_cursor == len(brackets)
    print(f"[Band {band_id} AmpLink] Compiling {len(tasks)} modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), tasks))
    print(f"[Band {band_id} AmpLink] All {len(tasks)} modules OK!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
