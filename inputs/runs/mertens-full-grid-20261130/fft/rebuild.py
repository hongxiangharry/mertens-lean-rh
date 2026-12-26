"""Rebuild the Lean proofs for the two-pass FFT using prepared prior modules."""

import argparse
import os
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MODULES = ("ShiftedGrid", "Factor", "LinearReplay", "ListInput", "FixedEquality",
           "FactorBatch", "CrossFactors", "ShiftedIngress")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--dependency", type=Path, action="append", default=[])
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    env["LEAN_PATH"] = os.pathsep.join(
        [str(output), *(str(p.resolve()) for p in args.dependency), env.get("LEAN_PATH", "")]
    ).rstrip(os.pathsep)
    lean = args.lean.resolve()
    subprocess.run([lean, "--version"], check=True, env=env)
    for module in MODULES:
        result = subprocess.run(
            [lean, "-j1", f"--root={HERE}", "-o", output / f"{module}.olean",
             HERE / f"{module}.lean"],
            env=env, capture_output=True, text=True,
        )
        print(result.stdout + result.stderr, end="", flush=True)
        result.check_returncode()
        axioms = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        if not axioms or any(set(row.split(", ")) - ALLOWED for row in axioms):
            raise RuntimeError(f"missing or unexpected axiom audit in {module}")


if __name__ == "__main__":
    main()
