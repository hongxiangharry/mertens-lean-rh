"""Verify and render Range-3 `Band256.lean` strictly from static Release data.

Reads the 26 static integral cells from `data/right/cells.json` and the 256 zero
brackets from `data/zeros/{000001,000129}/manifest.json`, verifies every rational
guard and phase-saving bound in exact arithmetic, and renders `Band256.lean` for
Lean 4 kernel verification. Contains NO cell-search or proposing algorithm.
"""
from __future__ import annotations

from fractions import Fraction
import json
from math import ceil, floor, isqrt
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "phases"))
from phase_rows import lean_ratio, make_row  # noqa: E402

BASE = 118_098_000_000_000
START = 104_000_000_000_000 - 1
K = 2_356_193
D = 10_500_000
C = Fraction("29.37191")
TRIANGLE = Fraction("2.309") * D * (D - 1) + 536000 * D
SCALE = 10**10


def evaluate_cell(lo: int, hi: int, brackets: list[tuple[Fraction, Fraction]]):
    """Exact rational verification of one supplied cell [lo, hi]."""
    ylo, yhi = lo + D, hi + D
    zlo, zhi = 1 - Fraction(ylo, BASE), 1 - Fraction(yhi, BASE)
    poly = lambda z: -z - z**2 / 2 - z**3 / 3
    error = lambda z: abs(z) ** 4 / (1 - abs(z))
    log_lo = Fraction("32.40253586") + poly(zlo) - error(zlo)
    log_hi = Fraction("32.40253595") + poly(zhi) + error(zhi)
    center = Fraction(round((log_lo + log_hi) * SCALE / 2), SCALE)
    radius = Fraction(ceil(max(center - log_lo, log_hi - center) * SCALE), SCALE)
    rows = [make_row(a, b, center, K, digits=7) for a, b in brackets]
    score = 2 * (sum(row.lower for row in rows) - len(rows) * radius)
    score = Fraction(floor(score * SCALE), SCALE)
    sqrt_lo, sqrt_hi = isqrt(lo), isqrt(yhi) + 1
    upper = (
        Fraction(yhi, K + 1)
        + (C - score) * sqrt_hi
        + C + 4 - D
        + Fraction(K, ylo) * TRIANGLE
    )
    budget = Fraction(2964, 10**9) * lo + Fraction(83865, 10**5) * sqrt_lo
    return (budget - upper, lo, hi, center, radius, score, sqrt_lo, sqrt_hi, rows)


def load_and_verify_cells(data_dir: Path):
    """Load the 26 static cells from data/right/cells.json and verify every bound."""
    m1 = json.loads((data_dir / "zeros/000001/manifest.json").read_text())
    m2 = json.loads((data_dir / "zeros/000129/manifest.json").read_text())
    raw_brackets = m1["brackets"][:128] + m2["brackets"][:128]
    assert len(raw_brackets) == 256, f"Expected 256 brackets, got {len(raw_brackets)}"
    brackets = [(Fraction(lo, 10**8), Fraction(hi, 10**8)) for lo, hi in raw_brackets]

    stored = json.loads((data_dir / "right/cells.json").read_text())
    cell_specs = stored["cells"]
    assert len(cell_specs) == 26, f"Expected 26 cells in cells.json, got {len(cell_specs)}"

    verified = []
    cursor = START
    for idx, spec in enumerate(cell_specs):
        lo, hi = int(spec["ell"]), int(spec["r"])
        assert lo == cursor, f"Cell {idx} gap/overlap: expected ell={cursor}, got {lo}"
        assert hi > lo, f"Cell {idx} empty: [{lo}, {hi}]"
        res = evaluate_cell(lo, hi, brackets)
        margin, _, _, center, radius, score, sqrt_lo, sqrt_hi, rows = res
        assert margin > 0, f"Cell {idx} non-positive margin: {margin}"
        assert score <= C, f"Cell {idx} score exceeds A: {score} > {C}"
        assert sqrt_lo == int(spec["z_minus"]) and sqrt_hi == int(spec["z_plus"])
        assert score.numerator == int(spec["q0_num"]) and score.denominator == int(spec["q0_den"])
        assert center.numerator == int(spec["v_num"]) and center.denominator == int(spec["v_den"])
        assert radius.numerator == int(spec["delta_num"]) and radius.denominator == int(spec["delta_den"])
        verified.append(res)
        cursor = hi
    assert cursor == BASE, f"Cells end at {cursor}, expected {BASE}"
    return verified


def render_band256_module(cells) -> str:
    """Render the complete `Band256.lean` module checked by Lean 4."""
    out = [
        "module",
        "public import Zero256",
        "public import FourRoots",
        "public import PhaseBand",
        "@[expose] public section",
        "",
        "open Real MertensKernel",
        "open MertensZeroReplay",
        "",
        "namespace MertensAdaptive.Band256",
        "",
        "set_option maxRecDepth 10000",
        "set_option maxHeartbeats 4000000",
        "",
    ]
    for index, (_, lo, hi, center, radius, score, sqrt_lo, sqrt_hi, rows) in enumerate(cells):
        out += [
            f"private def cell{index} : Cell := ⟨{lo}, {hi}, {K}, {D},",
            f"    {sqrt_lo}, {sqrt_hi}, {lean_ratio(C)}, {lean_ratio(score)}⟩",
            "",
            f"private theorem guards{index} : cell{index}.Guards := by decide +kernel",
            "",
            f"private noncomputable def phases{index} : Fin Zero256.rows.length → Phase.Row :=",
            "  ![" + ",\n    ".join(row.lean() for row in rows) + "]",
            "",
            f"private theorem score{index} : cell{index}.ScoreBound := by",
            f"  exact scoreFromRows Zero256.certified cell{index} {lean_ratio(center)}",
            f"    {lean_ratio(radius)} phases{index}",
            *["    (by decide +kernel)"] * 6,
            "",
        ]
    out += [
        "private def cells : List Cell := [" + ", ".join(f"cell{i}" for i in range(len(cells))) + "]",
        "",
        "theorem budget (hRH : RiemannHypothesis) {t : ℝ}",
        f"    (hl : {START} ≤ t) (hu : t ≤ {BASE}) :",
        "    t - Chebyshev.psi t ≤ 2964e-9*t + 0.83865*√t := by",
        f"  apply budgetOfChain hRH (start := {START}) (stop := {BASE}) (cells := cells)",
        "    (by decide +kernel) _ hl hu (by decide)",
        "  intro p hp",
        "  simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hp",
        "  rcases hp with " + " | ".join("rfl" for _ in cells),
    ]
    for index in range(len(cells)):
        out += [
            f"  · refine ⟨guards{index}, score{index}, ?_⟩",
            f"    convert MertensShiftedCutoff.smoothing_spectral_bound hRH using 1 <;> norm_num [cell{index}]",
        ]
    out += [
        "",
        "theorem fourRoots : FiniteScoreNumerical.FourRoots := MertensAdaptive.FourRootsCert.fourRoots",
        "",
        "theorem lower (hRH : RiemannHypothesis) {x : ℝ}",
        "    (hx : 104000000000000 ≤ x) : GoldbachMertensTight.StrictLowerBound x :=",
        "  lowerAboveBand hRH fourRoots (L := 103999999999999) (by norm_num) (fun _ => budget hRH)",
        "    x (by linarith only [hx])",
        "",
        "#print axioms fourRoots",
        "#print axioms budget",
        "#print axioms lower",
        "",
        "end MertensAdaptive.Band256",
        "",
    ]
    return "\n".join(out)
