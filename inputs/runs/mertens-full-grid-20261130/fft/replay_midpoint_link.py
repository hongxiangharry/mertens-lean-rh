"""Identify the midpoint list used by the coefficient checker with certified zeros."""
import argparse
import json
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from replay_fast import build_lean, header


SOURCE = header(["MertensFullAdaptiveZeros", "FFTCoefficientData"], "ZeroIngress") + """
open MertensZeroReplay

def zeroCodes : List Nat := MertensFullAdaptiveZeros.rows.map (fun r => r.lo + r.hi)

private theorem codesChecked : (Coefficients.midpointCodes == zeroCodes) = true := by
  decide +kernel

/-- The ordinate numerators in the FFT input buckets are precisely the
certified bracket midpoint numerators, in order and without repetition. -/
theorem midpointCodes_eq : Coefficients.midpointCodes = zeroCodes :=
  eq_of_beq codesChecked

#print axioms midpointCodes_eq
end MertensFullGrid.Fast.ZeroIngress
"""

PILOT = header(["AdaptiveZeros000001", "CoeffRows00000"], "ZeroIngressPilot") + """
open MertensZeroReplay

def firstCoefficientCodes : List Nat :=
  ((Coeff.Run00000.records.flatMap Prod.fst).take 128).map Coeff.gammaCode

def firstZeroCodes : List Nat :=
  AdaptiveZeros000001.rows.map (fun r => r.lo + r.hi)

private theorem codesChecked : (firstCoefficientCodes == firstZeroCodes) = true := by
  decide +kernel

theorem first128_match : firstCoefficientCodes = firstZeroCodes :=
  eq_of_beq codesChecked

#print axioms first128_match
end MertensFullGrid.Fast.ZeroIngressPilot
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("zeros", type=Path)
    parser.add_argument("zeta", type=Path)
    parser.add_argument("fft", type=Path)
    parser.add_argument("coefficients", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--first128", action="store_true")
    args = parser.parse_args()
    zero_directory = args.zeros.resolve() / ("000001" if args.first128 else "joined")
    imports = json.loads((zero_directory / "import-arts.json").read_text())
    if not args.first128:
        module = "MertensFullAdaptiveZeros"
        imports[module] = [[str(zero_directory / f"{module}.olean")]]
    external = tuple(Path(p).resolve() for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)
    build = args.output.resolve()
    build.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="mertens-midpoint-link-") as temp:
        name = "FFTZeroIngressPilot" if args.first128 else "FFTZeroIngress"
        source = Path(temp).resolve() / f"{name}.lean"
        source.write_text(PILOT if args.first128 else SOURCE)
        build_lean(args.lean.resolve(), source, build, args.fft.resolve(), 1,
                   additional=(args.coefficients.resolve(), args.zeta.resolve(),
                               args.zeros.resolve() / "000001/lib", *external),
                   import_map=imports)


if __name__ == "__main__":
    main()
