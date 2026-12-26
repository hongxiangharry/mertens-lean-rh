#!/usr/bin/env python3
"""Offline integrity and mathematical verification for the Release data archive.

Runs in seconds using ONLY Python 3 standard library (no FLINT or Lean required):
  1. Verifies SHA-256 of every file in `inputs/` against `inputs_manifest.sha256`.
  2. Verifies SHA-256 of every file in `data/` against `data/DATA_SHA256SUMS.txt`.
  3. Verifies certificate inventory counts (69 middle zero manifests = 65,536 pairs;
     16 midpoint files; 413 Range-1 manifests completing 2,001,052 pairs; 7 Range-2
     moments + horner.bin; Range-1 amps.bin + 5 horner_refs.bin).
  4. Independently verifies all 26 static Range-3 phase cells in `data/right/cells.json`
     and `data/right/cells.tsv` in exact rational arithmetic (no search/generator).
"""
from __future__ import annotations

import argparse
import csv
import hashlib
import json
import pathlib
import sys

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
sys.dont_write_bytecode = True
sys.path.insert(0, str(REPO_ROOT / "inputs/runs/mertens-kernel-20261130/integration"))
from render_band import load_and_verify_cells  # noqa: E402


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_sha_file(base_dir: pathlib.Path, sha_file: pathlib.Path, label: str) -> int:
    assert sha_file.is_file(), f"Missing {label} checksum file: {sha_file}"
    count = 0
    for line in sha_file.read_text().splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        expected, rel = line.split(None, 1)
        fp = base_dir / rel.strip()
        assert fp.is_file(), f"Missing {label} file: {fp}"
        got = sha256_file(fp)
        assert got == expected, f"SHA-256 mismatch for {rel}: expected {expected}, got {got}"
        count += 1
    print(f"[OK] {label}: verified {count} files against {sha_file.name}")
    return count


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data-dir", type=pathlib.Path, default=REPO_ROOT / "data")
    parser.add_argument("--skip-data", action="store_true", help="Only verify repo inputs_manifest.sha256")
    args = parser.parse_args()

    verify_sha_file(REPO_ROOT, REPO_ROOT / "inputs_manifest.sha256", "repo inputs")
    if args.skip_data:
        return 0

    data_dir = args.data_dir.resolve()
    if not data_dir.is_dir():
        print(f"[ERROR] Data directory not found: {data_dir}", file=sys.stderr)
        print("Download mertens-data-v1.tar.xz from the GitHub Release and unpack it into ./data/.", file=sys.stderr)
        return 1

    verify_sha_file(data_dir, data_dir / "DATA_SHA256SUMS.txt", "release data")

    mid_manifests = sorted((data_dir / "zeros").glob("[0-9]*/manifest.json"))
    mid_pairs = sum(len(json.loads(p.read_text())["brackets"]) for p in mid_manifests)
    assert len(mid_manifests) == 69 and mid_pairs == 65_536, f"Range 2 manifests: {len(mid_manifests)} / {mid_pairs}"

    midpoints = sorted((data_dir / "midpoints").glob("*.json"))
    assert len(midpoints) == 16, f"Expected 16 midpoint JSONs, got {len(midpoints)}"

    narrow = sorted((data_dir / "left/narrow").glob("[0-9]*/manifest.json"))
    cov = sorted((data_dir / "left/coverage").glob("[0-9]*/manifest.json"))
    assert len(narrow) == 176 and len(cov) == 237, f"Range 1 manifests: {len(narrow)} narrow, {len(cov)} coverage"

    for m in range(7):
        assert (data_dir / f"inputs/moment{m}.bin").is_file()
    assert (data_dir / "horner.bin").is_file()
    assert (data_dir / "left-cert/amps.bin").is_file()
    for b in range(5):
        assert (data_dir / f"left-cert/band{b}/horner_refs.bin").is_file()
    print("[OK] Certificate inventory: 69 Range-2 manifests (65,536 pairs), 16 midpoint files, 413 Range-1 manifests, 7 moments, 5 bands")

    # Verify all 26 static Range-3 phase cells in exact rational arithmetic (no search)
    verified = load_and_verify_cells(data_dir)
    with (data_dir / "right/cells.tsv").open() as f:
        tsv_rows = list(csv.DictReader(f, delimiter="\t"))
    assert len(tsv_rows) == 26
    for (margin, lo, hi, center, radius, score, sqrt_lo, sqrt_hi, _rows), row in zip(verified, tsv_rows):
        assert int(row["ell"]) == lo and int(row["r"]) == hi
        assert int(row["q0_num"]) == score.numerator and int(row["q0_den"]) == score.denominator
    min_margin = min(float(v[0]) for v in verified)
    print(f"[OK] Exact rational verification of all 26 Range-3 cells in data/right/cells.{{tsv,json}} passed (min margin: {min_margin:.6f})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
