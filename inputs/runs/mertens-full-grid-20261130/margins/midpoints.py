"""Pure-Python reader for the 16 Range-2 midpoint JSON files from the Release data archive."""
from __future__ import annotations

import json
from pathlib import Path

COUNT = 65_536
SCALE = 10**8
MAX_RADIUS = 250_000
CUTOFF = 2_500
REFINE = 0


def read_chunks(directory: Path):
    """Yield canonical Range-2 bracket endpoints in order and validate completeness."""
    ordinal = 1
    last = 0
    for path in sorted(Path(directory).glob("*.json")):
        batch = json.loads(path.read_text())
        expected = (ordinal, SCALE, MAX_RADIUS, CUTOFF, REFINE)
        actual = tuple(batch[key] for key in ("first", "scale", "max_radius", "cutoff", "refine"))
        if expected != actual:
            raise ValueError(f"{path}: expected header {expected}, found {actual}")
        for lo, hi, method in batch["rows"]:
            if not (0 < lo < hi and last <= lo and method in ("em", "rs")):
                raise ValueError(f"{path}: invalid bracket at candidate {ordinal}")
            yield lo, hi
            ordinal += 1
            last = hi
    if ordinal != COUNT + 1:
        raise ValueError(f"expected {COUNT} candidates; found {ordinal - 1}")
