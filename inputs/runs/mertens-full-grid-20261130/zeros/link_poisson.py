#!/usr/bin/env python3
"""Recompute the left Poisson budget from the audited middle zero brackets."""

import argparse
import json
from pathlib import Path

from link_budget import build
from stitch import batches


def render(zero_run, data):
    root = "MertensFullAdaptiveZeros"
    lines = [
        "module",
        "public import ScreenPoisson",
        "public import ScreenEuler",
        f"public import {root}",
        "@[expose] public section",
        "",
        "namespace MertensFullGrid.TiltedKernel",
        "open MertensZeroReplay",
        "open scoped BigOperators",
        "set_option maxRecDepth 30000",
        "set_option maxHeartbeats 5000000",
        "set_option linter.unusedTactic false",
        "set_option linter.unreachableTactic false",
    ]
    scale = 10**8
    units = 10**15

    def tree(lo, hi):
        tag = f"b{lo}_{hi}"
        if lo + 1 == hi:
            module = data[lo][0]
            first = int(module[-6:])
            rows = json.loads((zero_run / f"{first:06d}" / "manifest.json").read_text())["brackets"]
            value = sum(4 * scale**2 * units // (scale**2 + 4 * upper**2) for _, upper in rows)
            row_expr = f"{module}.rows"
            proof = "by decide +kernel"
        else:
            mid = (lo + hi) // 2
            left, left_value = tree(lo, mid)
            right, right_value = tree(mid, hi)
            value = left_value + right_value
            row_expr = f"{root}.{tag}_rows"
            proof = (
                f"by rw [{row_expr}, List.map_append, List.sum_append, {left}, {right}] <;> "
                "decide +kernel"
            )
        lemma = f"poisson_{tag}"
        lines.append(f"private theorem {lemma} : ({row_expr}.map poissonPairUnits).sum = {value} := {proof}")
        return lemma, value

    lemma, value = tree(0, len(data))
    lines.extend([
        f"theorem full_poisson_units : ({root}.rows.map poissonPairUnits).sum = {value} := {lemma}",
        f"theorem full_poisson_lower : (0.02306470 : ℝ) ≤ ∑ i : Fin {root}.rows.length,",
        f"      1 / (1/4 + ({root}.certified.ordinate i)^2) := by",
        f"  have h := poisson_pair_budget {root}.certified (fun i => ({root}.certified.ordinate_pos i).le)",
        "  rw [full_poisson_units] at h",
        "  exact le_trans (by norm_num) h",
        "theorem full_screen_covered_through_126 (hRH : RiemannHypothesis)",
        "    (z : ButheExactPrimitive.XiZero) (hz : |z.val.im| ≤ 126) :",
        f"    (∃ sign i, signedOrdinate {root}.certified sign i = z) ∧",
        "      analyticOrderNatAt Complex.riemannXi z.val = 1 :=",
        f"  screen_covered_through_126 hRH (MertensGamma.gamma_bounds.2.trans (by norm_num))",
        f"    {root}.certified full_poisson_lower z hz",
        "#print axioms full_poisson_units",
        "#print axioms full_poisson_lower",
        "#print axioms full_screen_covered_through_126",
        "end MertensFullGrid.TiltedKernel",
        "",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zero-run", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    zero_run = args.zero_run.resolve()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    data, imports = batches(zero_run, 1, 65536)
    module = "MertensFullAdaptiveZeros"
    imports[module] = [[str(zero_run / "joined" / (module + ".olean"))]]
    build(args.lean, out, "FullScreenPoisson", render(zero_run, data), imports)


if __name__ == "__main__":
    main()
