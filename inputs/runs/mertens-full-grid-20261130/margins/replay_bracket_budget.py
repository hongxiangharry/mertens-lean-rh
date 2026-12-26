"""Recompute midpoint mass and proxy-penalty bounds in the Lean kernel."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import time

from midpoints import COUNT, SCALE, read_chunks


HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def _default_toolchain():
    lean_env = os.environ.get("MERTENS_LEAN_BIN")
    lean = (shutil.which(lean_env) or lean_env) if lean_env else shutil.which("lean")
    return Path(os.path.abspath(os.path.expanduser(lean))).parent if lean else Path(".")


TOOLCHAIN = _default_toolchain()


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def run_checked(argv, env, cwd=None):
    result = subprocess.run(argv, cwd=cwd, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    if "uses `sorry`" in result.stdout or "sorryAx" in result.stdout:
        raise RuntimeError(result.stdout)
    if any({a.strip() for a in match.split(",")} - ALLOWED for match in
           re.findall(r"depends on axioms: \[([^\]]+)\]", result.stdout)):
        raise RuntimeError(result.stdout)
    return result.stdout.strip()


BUDGET_SCALE = 10**15
K = 1550001


def ceiling(num, den):
    return (num + den - 1)//den


def expected(rows):
    mass_num = 4*SCALE*BUDGET_SCALE
    penalty_num = 2*SCALE*SCALE*BUDGET_SCALE
    return (sum(mass_num//(lo+hi) for lo, hi in rows),
            sum(ceiling(mass_num, lo+hi) for lo, hi in rows),
            sum(ceiling(penalty_num, lo*lo) for lo, _ in rows)
            + len(rows)*ceiling(4*BUDGET_SCALE, K))


def module_name(first):
    return f"BracketBudget{first:06}"


def prepare(rows, start):
    name = module_name(start)
    if any(not (0 < lo < hi < (1 << 43)) for lo, hi in rows):
        raise ValueError(f"bracket outside the packed endpoint domain at {start}")
    literals = ",\n".join(f"  {lo+(hi<<43):#x}" for lo, hi in rows)
    return f"""import BracketBudgetBasics

namespace MertensFullGrid

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rows{name} : List Nat := [
{literals}]

theorem checked{name} : bracketBudget rows{name} = {expected(rows)} := by
  decide +kernel

#print axioms checked{name}

end MertensFullGrid
"""


def verify_zero_manifests(args, directory, canonical, exe, env):
    common = args.zero_run / "000001" / "lib"
    env["LEAN_PATH"] = os.pathsep.join([env["LEAN_PATH"], str(common), str(args.zeta_build)])
    total = 0
    last = 0
    merged_rows = []
    for record in sorted(args.zero_run.glob("[0-9][0-9][0-9][0-9][0-9][0-9]/manifest.json")):
        if not (record.parent / "import-arts.json").is_file():
            continue
        claim = json.loads(record.read_text())
        first, actual = claim["first"], claim["brackets"]
        stop = first + len(actual)
        if not (last <= first-1 < stop-1 <= COUNT and claim["scale"] == SCALE):
            raise ValueError(f"invalid manifest range or scale in {record}")
        baseline = canonical[first-1:stop-1]
        # Certified subintervals with identical midpoints preserve the mass and
        # can only improve the upper penalty derived from the lower endpoint.
        if any(not (a <= x < y <= b and a+b == x+y)
               for (a, b), (x, y) in _zip_strict(baseline, actual)):
            raise ValueError(f"certified bracket fails to refine the canonical candidate in {record}")
        module = f"AdaptiveZeros{first:06}"
        if claim["lean_namespace"] != f"MertensZeroReplay.{module}":
            raise ValueError(f"wrong Lean namespace in {record}")
        name = f"ImportedBudget{first:06}"
        source = directory / (name + ".lean")
        setup = directory / (name + ".setup.json")
        artifacts = json.loads((record.parent / "import-arts.json").read_text())
        setup.write_text(json.dumps({"name": name, "isModule": True, "importArts": artifacts,
                                     "dynlibs": [], "plugins": [], "options": {}}))
        nums = ", ".join(str(lo+hi) for lo, hi in baseline)
        source.write_text(f"""module
import {module}
import BracketBudgetBasics

open MertensFullGrid
open MertensZeroReplay

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem importedBudget :
    bracketBudget ({module}.rows.map (fun r => r.lo + r.hi*2^43)) = {expected(actual)} := by
  decide +kernel

theorem matchingMidpoints : ({module}.rows.map (fun r => r.lo+r.hi)) = [{nums}] := by
  decide +kernel

theorem linkedCertificate : Certificate {module}.rows ∧
    bracketBudget ({module}.rows.map (fun r => r.lo + r.hi*2^43)) = {expected(actual)} :=
  ⟨{module}.certified, importedBudget⟩

#print axioms importedBudget
#print axioms matchingMidpoints
#print axioms linkedCertificate
""")
        output = run_checked([exe, "-j1", "--root="+str(directory), "--setup="+str(setup), source], env)
        total += len(actual)
        last = stop-1
        merged_rows.extend(actual)
        print(f"linked existing zero certificate {first}–{stop-1}: {expected(actual)}\n{output}", flush=True)
    print(f"linked {total} available zero certificates to budget rows", flush=True)
    if total == COUNT:
        verify_global_budget(args, directory, merged_rows, exe, env)


def verify_global_budget(args, directory, rows, exe, env):
    joined = args.zero_run / "joined"
    certificate = joined / "certificate.json"
    if not certificate.is_file():
        return
    metadata = json.loads(certificate.read_text())
    if (metadata["first"], metadata["count"]) != (1, COUNT):
        return
    name = "ImportedFullBudget"
    source = directory / (name + ".lean")
    setup = directory / (name + ".setup.json")
    artifacts = json.loads((joined / "import-arts.json").read_text())
    setup.write_text(json.dumps({"name": name, "isModule": True, "importArts": artifacts,
                                 "dynlibs": [], "plugins": [], "options": {}}))
    source.write_text(f"""module
import MertensFullAdaptiveZeros
import BracketBudgetBasics

open MertensFullGrid MertensZeroReplay
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem importedFullBudget :
    bracketBudget (MertensFullAdaptiveZeros.rows.map (fun r => r.lo + r.hi*2^43)) =
      {expected(rows)} := by
  decide +kernel

#print axioms importedFullBudget
""")
    print(run_checked([exe, "-j1", "--root="+str(directory), "--setup="+str(setup), source], env),
          flush=True)
    print(f"linked global bracket budget for {COUNT} zeros: {expected(rows)}", flush=True)


def run(args, directory, rows):
    env = dict(os.environ)
    env["PATH"] = str(args.bin) + os.pathsep + env["PATH"]
    mathlib_lp = os.environ.get("MERTENS_MATHLIB_LEAN_PATH") or run_checked(
        [args.bin / "lake", "env", "printenv", "LEAN_PATH"], env,
        cwd=os.environ.get("MERTENS_MATHLIB_DIR") or None)
    env["LEAN_PATH"] = str(directory) + os.pathsep + mathlib_lp
    exe = args.bin / "lean"
    print(run_checked([exe, "--version"], env), flush=True)
    run_checked([exe, "-j1", "--root="+str(HERE), "-o", directory / "BracketBudgetBasics.olean",
                 HERE / "BracketBudgetBasics.lean"], env)
    if args.zero_run:
        verify_zero_manifests(args, directory, rows, exe, env)
        return

    def build(start, block):
        begin = time.monotonic()
        source = directory / f"{module_name(start)}.lean"
        source.write_text(prepare(block, start))
        output = run_checked([exe, "-j1", "--root="+str(directory), "-o",
                              source.with_suffix(".olean"), source], env)
        source.unlink()
        return f"[{start},{start+len(block)}) {expected(block)} in {time.monotonic()-begin:.2f}s. {output}"

    offsets = range(0, COUNT, args.chunk)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        work = [pool.submit(build, start, rows[start:start+args.chunk]) for start in offsets]
        for one in work:
            print(one.result(), flush=True)

    imports = "\n".join(f"import {module_name(start)}" for start in offsets)
    components = ", ".join(f"bracketBudget rows{module_name(start)}" for start in offsets)
    checked = ", ".join(f"checked{module_name(start)}" for start in offsets)
    aggregate = directory / "Aggregate.lean"
    aggregate.write_text(f"""{imports}

namespace MertensFullGrid

def budgets : Nat × Nat × Nat := [{components}].foldl
  (fun (la, ha, pa) (lb, hb, pb) => (la+lb, ha+hb, pa+pb)) (0,0,0)

theorem budgets_eq : budgets = {expected(rows)} := by
  unfold budgets
  simp only [{checked}]
  decide +kernel

theorem budgets_bounds : 12885005000000000 ≤ budgets.1 ∧
    budgets.2.1 ≤ 12885006000000000 ∧ budgets.2.2 ≤ 215273062000000 := by
  rw [budgets_eq]
  decide +kernel

#print axioms budgets_eq
#print axioms budgets_bounds

end MertensFullGrid
""")
    print(run_checked([exe, "-j1", "--root="+str(directory), aggregate], env), flush=True)
    print(f"candidate count={len(rows)}, scale={BUDGET_SCALE}, aggregate={expected(rows)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--bin", type=Path, default=TOOLCHAIN)
    parser.add_argument("--chunk", type=int, default=4096)
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--zero-run", type=Path,
                        help="replay budget checks directly on currently certified public zero batches")
    parser.add_argument("--zeta-build", type=Path, help="the dependency build for the zero batches")
    args = parser.parse_args()
    if args.chunk <= 0 or args.jobs <= 0:
        parser.error("chunk and jobs must be positive")
    if args.zero_run and not args.zeta_build:
        parser.error("--zero-run requires --zeta-build")
    rows = list(read_chunks(args.directory))
    with tempfile.TemporaryDirectory(prefix="mertens-bracket-budget-") as directory:
        run(args, Path(directory), rows)


if __name__ == "__main__":
    main()
