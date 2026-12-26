#!/usr/bin/env python3
"""Generate and replay per-band coefficient bucket modules (bucketFastGuard + momentGuard)."""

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
from replay_left_band import (
    BANDS,
    NUM_BINS,
    TERMS,
    compute_buckets,
    get_amps,
    load_brackets,
)

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


PAIR_BIAS = 1 << 70
PAIR_SHIFT = 1 << 71


def pack_pair(re: int, im: int) -> int:
    a = re + PAIR_BIAS
    b = im + PAIR_BIAS
    assert 0 <= a < PAIR_SHIFT and 0 <= b < PAIR_SHIFT, f"pair out of range: {(re, im)}"
    return a + b * PAIR_SHIFT


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--band", type=int, choices=(0, 1, 2, 3, 4), required=True)
    parser.add_argument("--jobs", type=int, default=16)
    parser.add_argument("--bins-per-mod", type=int, default=512)
    args = parser.parse_args()
    root = args.root.resolve()
    band_id = args.band
    brackets = load_brackets(root)
    amps = get_amps(root, brackets)
    bins_items, sums, origin_num, center_num = compute_buckets(band_id, brackets, amps)
    print(f"[Band {band_id} Buckets] Prepared {NUM_BINS} bins ({len(brackets)} zeros)", flush=True)

    bdir = root / "left-cert" / f"band{band_id}" / "buckets"
    src_dir = bdir / "src"
    lib_dir = bdir / "lib"
    log_dir = bdir / "logs"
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
    bpm = args.bins_per_mod
    for idx, b_start in enumerate(range(0, NUM_BINS, bpm)):
        b_end = min(b_start + bpm, NUM_BINS)
        mname = f"B{band_id}Bucket{idx:04d}"
        lines = [
            "module",
            "public import LeftBucketFast",
            "@[expose] public section",
            f"namespace MertensFullGrid.LeftCoeff.{mname}",
            "open MertensFullGrid.LeftCoeff",
            "set_option maxRecDepth 200000",
            "set_option maxHeartbeats 0",
            f"def originNum : Int := {origin_num}",
            f"def centerNum : Int := {center_num}",
        ]
        # Split bins in this module into groups of 64 as flat List Nat for instant elaboration
        gnames = []
        gchecks = []
        for g_idx, g_start in enumerate(range(b_start, b_end, 64)):
            g_end = min(g_start + 64, b_end)
            nums: list[str] = []
            for m in range(g_start, g_end):
                items_m = bins_items[m]
                nums.append(str(m))
                nums.append(str(len(items_m)))
                for w, (re_i, im_i) in items_m:
                    nums.append(str(w))
                    nums.append(str(pack_pair(re_i, im_i)))
                for p in range(TERMS):
                    nums.append(str(pack_pair(sums[p][m][0], sums[p][m][1])))
            gn = f"g{g_idx}"
            cn = f"c{g_idx}"
            gnames.append(gn)
            gchecks.append(cn)
            lines.append(f"def {gn} : List Nat := [{', '.join(nums)}]")
            lines.append(
                f"private theorem {cn} : checkPackedBins originNum centerNum {gn} = true := by decide +kernel"
            )
        lines.extend([
            f"def bins : List (Nat × List (Nat × Pair) × List Pair) := [{', '.join(f'unpackBins {g}' for g in gnames)}].flatten",
            f"theorem checked : bins.all (fun (m, items, ws) => checkBinFast originNum centerNum m items ws) = true := by",
            f"  simp only [bins, List.all_flatten, List.all_cons, List.all_nil, {', '.join(f'checkPackedBins_sound {c}' for c in gchecks)}, Bool.and_self]",
            f"#print axioms checked",
            f"end MertensFullGrid.LeftCoeff.{mname}",
            "",
        ])
        tasks.append((mname, "\n".join(lines), {f"MertensFullGrid.LeftCoeff.{mname}.checked"}))

    print(f"[Band {band_id} Buckets] Compiling {len(tasks)} modules ({args.jobs} workers)...", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        list(pool.map(lambda t: compile_one(*t), tasks))
    print(f"[Band {band_id} Buckets] All {len(tasks)} modules OK!", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
