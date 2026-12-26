#!/usr/bin/env python3
"""Link audited zero witnesses to their integer midpoint and real spectral budgets."""

import argparse
from pathlib import Path
import json
import re
import subprocess

from stitch import batches
from stream import WORKSPACE, adaptive, plan_rows, write_json


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def totals(rows):
    scale, denominator = adaptive.SCALE, adaptive.ERROR_SCALE
    a = 4 * scale * denominator
    p = 2 * scale * scale * denominator
    ceil = adaptive.ceil_div
    return (sum(a // (lo + hi) for lo, hi in rows),
            sum(ceil(a, lo + hi) for lo, hi in rows),
            sum(ceil(p, lo * lo) + ceil(4 * denominator, 1550001) for lo, _ in rows))


def lean_tuple(values):
    return "(" + ", ".join(str(n) for n in values) + ")"


def leaf(name, zero_module, codes, budget):
    values = ", ".join(map(str, codes))
    return f"""module
public import CertifiedBudget
public import {zero_module}
@[expose] public section

namespace MertensFullGrid.{name}

open MertensZeroReplay
open MertensZeroReplay.BracketError MertensKernel.Phase
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

abbrev rows := {zero_module}.rows
def codes : List ℕ := [{values}]

theorem codes_eq : midpointCodes rows = codes := by decide +kernel
theorem budget_eq : bracketBudget (rows.map packedBracket) = {lean_tuple(budget)} := by
  decide +kernel

theorem valid : ∀ r ∈ rows, 0 < r.lo ∧ r.lo < 2^43 := by
  have check : rows.all (fun r => decide (0 < r.lo ∧ r.lo < 2^43)) = true := by
    decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp check r hr)

theorem bounds :
    ({budget[0]} : ℝ) / budgetScale ≤ ∑ i : Fin rows.length, 2 / BracketError.midpoint rows[i] ∧
    (∑ i : Fin rows.length, 2 / BracketError.midpoint rows[i]) ≤ ({budget[1]} : ℝ) / budgetScale ∧
    (∑ i : Fin rows.length, 2 * proxyError 1550001 ({zero_module}.certified.ordinate i)) ≤
      ({budget[2]} : ℝ) / budgetScale :=
  certifiedBracketBudgets {zero_module}.certified
    (fun r hr => (valid r hr).1) (fun r hr => (valid r hr).2) budget_eq

#print axioms codes_eq
#print axioms budget_eq
#print axioms bounds

end MertensFullGrid.{name}
"""


def aggregate(name, entries, zero_name, full):
    lines = ["module", *(f"public import {entry[0]}" for entry in entries),
             f"public import {zero_name}", "@[expose] public section", "",
             f"namespace MertensFullGrid.{name}", "", "open MertensZeroReplay",
             "open MertensZeroReplay.BracketError MertensKernel.Phase",
             "open scoped BigOperators", "set_option maxRecDepth 20000",
             "set_option maxHeartbeats 5000000", ""]

    def join(lo, hi):
        if hi == lo + 1:
            return entries[lo]
        middle = (lo + hi) // 2
        l, lvalues = join(lo, middle)
        r, rvalues = join(middle, hi)
        branch = f"b{lo}_{hi}"
        values = tuple(a + b for a, b in _zip_strict(lvalues, rvalues))
        lines.extend([
            f"namespace {branch}", f"def rows := {l}.rows ++ {r}.rows",
            f"def codes := {l}.codes ++ {r}.codes",
            "theorem valid : ∀ z ∈ rows, 0 < z.lo ∧ z.lo < 2^43 := by",
            "  intro z hz",
            f"  exact (List.mem_append.mp hz).elim ({l}.valid z) ({r}.valid z)",
            "theorem codes_eq : midpointCodes rows = codes := by",
            f"  rw [rows, codes, midpointCodes_append, {l}.codes_eq, {r}.codes_eq]",
            f"theorem budget_eq : bracketBudget (rows.map packedBracket) = {lean_tuple(values)} := by",
            "  unfold rows",
            "  rw [bracketBudget_append",
            f"    (fun z hz => ({l}.valid z hz).2) (fun z hz => ({r}.valid z hz).2),",
            f"    {l}.budget_eq, {r}.budget_eq]",
            "  decide +kernel",
            f"end {branch}", "",
        ])
        return branch, values

    tree, values = join(0, len(entries))
    lines.extend([
        f"def canonicalCodes : List ℕ := {tree}.codes",
        f"theorem codes_eq : midpointCodes {zero_name}.rows = canonicalCodes := {tree}.codes_eq",
        f"theorem budget_eq : bracketBudget ({zero_name}.rows.map packedBracket) = {lean_tuple(values)} :=",
        f"  {tree}.budget_eq", "",
        "theorem bounds :",
        f"    ({values[0]} : ℝ) / budgetScale ≤ ∑ i : Fin {zero_name}.rows.length, 2 / BracketError.midpoint {zero_name}.rows[i] ∧",
        f"    (∑ i : Fin {zero_name}.rows.length, 2 / BracketError.midpoint {zero_name}.rows[i]) ≤ ({values[1]} : ℝ) / budgetScale ∧",
        f"    (∑ i : Fin {zero_name}.rows.length, 2 * proxyError 1550001 ({zero_name}.certified.ordinate i)) ≤",
        f"      ({values[2]} : ℝ) / budgetScale :=",
        f"  certifiedBracketBudgets {zero_name}.certified",
        f"    (fun z hz => ({tree}.valid z hz).1) (fun z hz => ({tree}.valid z hz).2) budget_eq",
    ])
    if full:
        lines.extend([
            "theorem midpointBounds :",
            f"    MidpointBounds (fun i : Fin {zero_name}.rows.length => BracketError.midpoint {zero_name}.rows[i])",
            f"      {zero_name}.certified.ordinate := by",
            f"  exact midpointBounds_of_certificate {zero_name}.certified {zero_name}.rows_length",
            f"    (fun z hz => ({tree}.valid z hz).1) (fun z hz => ({tree}.valid z hz).2) budget_eq",
            f"    (by decide) (by decide) (by decide) (by rw [{zero_name}.midpoint_error_units]; decide +kernel)",
            "#print axioms midpointBounds",
        ])
    lines.extend(["#print axioms codes_eq", "#print axioms budget_eq", "#print axioms bounds",
                  f"end MertensFullGrid.{name}", ""])
    return "\n".join(lines), values


def build(lean, output, name, source, imports):
    path = output / (name + ".lean")
    setup = output / (name + ".setup.json")
    target = output / (name + ".olean")
    log = output / (name + ".log")
    path.write_text(source)
    write_json(setup, {"name": name, "isModule": True, "importArts": imports,
                       "dynlibs": [], "plugins": [], "options": {}})
    command = [str(lean), "--root=" + str(output), "--setup=" + str(setup),
               "-o", str(target), str(path)]
    result = subprocess.run(command, cwd=WORKSPACE, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    log.write_text(result.stdout)
    print(result.stdout, end="", flush=True)
    audits = re.findall(r"depends on axioms: \[([^\]]+)\]", result.stdout)
    if result.returncode or "sorryAx" in result.stdout or not audits or any(
        {a.strip() for a in row.split(",")} - adaptive.AXIOMS for row in audits
    ):
        raise RuntimeError(f"{name} failed its budget or axiom audit")
    return [[str(target)]]


def run(args):
    args.out.mkdir(parents=True, exist_ok=True)
    data, imports = batches(args.zero_run, args.first, args.count)
    canonical = plan_rows(args)
    start = args.first
    entries = []
    for module, _, _, count, _ in data:
        info = json.loads((args.zero_run / f"{start:06d}" / "manifest.json").read_text())
        actual = info["brackets"]
        refs = canonical[start-args.first:start-args.first+count]
        code = [a + b for a, b, _ in refs]
        if code != [a + b for a, b in actual]:
            raise ValueError(f"midpoint disagreement in {module}")
        name = f"LinkedBudget{start:06d}"
        budget = totals(actual)
        arts = json.loads((args.zero_run / f"{start:06d}" / "import-arts.json").read_text())
        source = leaf(name, module, code, budget)
        if args.assemble_only:
            target = args.out / f"{name}.olean"
            prior = args.out / f"{name}.lean"
            log = (args.out / f"{name}.log").read_text()
            if (not target.is_file() or prior.read_text() != source
                or re.search(r"\berror(?:\(|:)|\bsorryAx\b", log)
                or f"{name}.bounds' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log):
                raise RuntimeError(f"missing or incompatible audited leaf {name}")
            imports[name] = [[str(target)]]
        else:
            imports[name] = build(args.lean, args.out, name, source, arts)
        entries.append((name, budget))
        start += count
    if len(entries) == 1:
        name, values = entries[0]
    else:
        full = args.first == 1 and args.count == 65536
        zero = "MertensFullAdaptiveZeros" if full else f"MertensJoinedZeros{args.first:06d}_{args.count}"
        name = "FullMidpointBudget" if full else f"LinkedMidpointBudget{args.first:06d}_{args.count}"
        source, values = aggregate(name, entries, zero, full)
        imports[zero] = [[str(args.zero_run / "joined" / (zero + ".olean"))]]
        imports[name] = build(args.lean, args.out, name, source, imports)
    write_json(args.out / "import-arts.json", imports)
    write_json(args.out / "budget.json", {"first": args.first, "count": args.count,
               "lean_namespace": "MertensFullGrid." + name, "units": values,
               "scale": adaptive.ERROR_SCALE})
    print(f"linked {args.count} checked zeros to midpoint codes and budget {values}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zero-run", required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--plan-dir", required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--out", required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--lean", required=True, type=lambda p: Path(p).resolve())
    parser.add_argument("--first", default=1, type=int)
    parser.add_argument("--count", default=65536, type=int)
    parser.add_argument("--assemble-only", action="store_true")
    parser.set_defaults(max_radius=250000, cutoff=2500, refine=0)
    args = parser.parse_args()
    if args.first <= 0 or args.count <= 0:
        parser.error("positive starting index and count required")
    run(args)


if __name__ == "__main__":
    main()
