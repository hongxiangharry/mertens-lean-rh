"""Emit independent Lean replays for the 512-stride slice of each moment."""

import argparse
import json
from pathlib import Path


def fixed_list(values):
    return ",\n".join(f"  ⟨({re}), ({im})⟩" for re, im in values)


def render(entry):
    degree = entry["p"]
    scale = 1 << 60
    return f"""import LinearReplay
import Factor

open MertensAdaptive MertensKernel.Phase
open scoped BigOperators

namespace MertensFullGrid.Slice{degree}

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def input : Array Fixed := ([
{fixed_list(entry['inputs'])}
] : List Fixed).toArray

def output : List Fixed := [
{fixed_list(entry['outputs'])}
]

/-- Exact equality with the externally proposed integer centers. -/
theorem exactCenters :
    (evaluateLinear {scale} 9 input).toList = output := by
  decide +kernel

private theorem inputSize : input.size = 512 := by decide +kernel

private theorem inputBound : within {entry['input_cap']} input = true := by decide +kernel

theorem centerError {{j : ℕ}} (hj : j < 512) :
    ‖radixDFT 512 (root 9) (fun k => (input.getD k default).value {scale}) j -
        ((output.toArray).getD j default).value {scale}‖ ≤
      error {scale} 0 (tableError {scale} 9) (({entry['input_cap']} : ℝ)/{scale}) 9 := by
  have h : output.toArray = evaluate {scale} 9 input := by
    rw [← exactCenters, evaluateLinear_eq]
  rw [h]
  exact fixedVector_error (s := {scale}) (d := 9) (by decide) (by decide)
    (by decide) input inputSize inputBound hj

/-- When the encoded residues are the folds of a full input vector,
this gives the error at every 512th output of the full transform. -/
theorem fullCenterError (f : ℕ → ℂ)
    (hfold : ∀ x < 512, (∑ y ∈ Finset.range 512, f (x+512*y)) =
      (input.getD x default).value {scale})
    {{j : ℕ}} (hj : j < 512) :
    ‖radixDFT 262144 (root 18) f (512*j) -
        ((output.toArray).getD j default).value {scale}‖ ≤
      error {scale} 0 (tableError {scale} 9) (({entry['input_cap']} : ℝ)/{scale}) 9 := by
  have h := strideDFT 9 9 f j
  change radixDFT 262144 (root 18) f (512*j) =
    radixDFT 512 (root 9) (fun x => ∑ y ∈ Finset.range 512, f (x+512*y)) j at h
  rw [h]
  have hc : radixDFT 512 (root 9) (fun x => ∑ y ∈ Finset.range 512, f (x+512*y)) j =
      radixDFT 512 (root 9) (fun k => (input.getD k default).value {scale}) j := by
    unfold radixDFT
    refine Finset.sum_congr rfl (fun x hx => ?_)
    dsimp only
    rw [hfold x (Finset.mem_range.mp hx)]
  rw [hc]
  exact centerError hj

#print axioms exactCenters
#print axioms centerError
#print axioms fullCenterError

end MertensFullGrid.Slice{degree}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--degree", type=int, choices=range(7))
    args = parser.parse_args()
    packet = json.loads(args.packet.read_text())
    if packet.get("scale") != 1 << 60 or packet.get("stride") != 512:
        parser.error("wrong fixed-point scale or transform stride")
    degrees = packet["degrees"]
    if sorted(row["p"] for row in degrees) != list(range(7)):
        parser.error("expected the seven distinct moment degrees")
    args.output.mkdir(parents=True, exist_ok=True)
    for entry in degrees:
        if args.degree is None or args.degree == entry["p"]:
            for field in ("inputs", "outputs"):
                if len(entry[field]) != 512:
                    parser.error(f"{field} must have 512 pairs")
                if any(len(pair) != 2 or any(type(x) is not int for x in pair)
                       for pair in entry[field]):
                    parser.error(f"{field} must contain exact integer pairs")
            cap = max(abs(a) + abs(b) for a, b in entry["inputs"])
            if entry["input_cap"] != cap:
                parser.error("inconsistent input cap")
            path = args.output / f"Slice{entry['p']}.lean"
            path.write_text(render(entry))


if __name__ == "__main__":
    main()
