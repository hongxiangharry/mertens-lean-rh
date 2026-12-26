"""Pure-Python module/JSON helpers for Lean zero-certificate stitching (no proposer)."""
from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[2]
ADAPTIVE = HERE.parents[1] / "mertens-adaptive-20261130" / "zeros"
sys.dont_write_bytecode = True
_spec = importlib.util.spec_from_file_location("adaptive_zero_render", ADAPTIVE / "replay.py")
adaptive = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(adaptive)


def write_json(destination: Path, data) -> None:
    temporary = destination.with_suffix(destination.suffix + ".tmp")
    temporary.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    temporary.replace(destination)


def module_source(text: str) -> str:
    """Wrap an ordinary Lean file as a `module` with public imports."""
    lines = text.splitlines()
    imports = []
    while lines and lines[0].startswith("import "):
        imports.append("public " + lines.pop(0))
    if not imports:
        raise ValueError("expected ordinary imports at the start of the source")
    return "\n".join(["module", *imports, "", "@[expose] public section", *lines, ""])


def plan_rows(args) -> list[tuple[int, int, str]]:
    """Read static ordered brackets from pre-supplied midpoint JSON files."""
    if args.plan_dir is None:
        raise ValueError("Static plan_dir (from Release data archive) is required.")
    first, stop = args.first, args.first + args.count
    rows: list[tuple[int, int, str]] = []
    for file in sorted(Path(args.plan_dir).glob("[0-9]*.json")):
        plan = json.loads(file.read_text())
        start = plan["first"]
        end = start + len(plan["rows"])
        if end <= first or start >= stop:
            continue
        lo, hi = max(first, start), min(stop, end)
        if lo != first + len(rows):
            raise ValueError(f"{file} introduces a gap or duplicate indices")
        rows.extend(tuple(row) for row in plan["rows"][lo - start : hi - start])
    if len(rows) != args.count:
        raise ValueError("plan files do not cover the requested indices")
    if any(type(a) is not int or type(b) is not int or not (0 < a < b) or kind not in {"rs", "em"}
           for a, b, kind in rows):
        raise ValueError("invalid ordered bracket or certification method")
    if any(prev[1] > cur[0] for prev, cur in zip(rows, rows[1:])):
        raise ValueError("overlapping brackets")
    return rows
