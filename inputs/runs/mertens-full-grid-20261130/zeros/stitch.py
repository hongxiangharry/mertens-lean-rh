#!/usr/bin/env python3
"""Prove the global certificate and exact error budget from verified batch interfaces."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from stream import WORKSPACE, adaptive, write_json


def batches(root, first, count):
    start, stop = first, first + count
    data, imports = [], {}
    for child in sorted(root.glob("[0-9][0-9][0-9][0-9][0-9][0-9]")):
        if int(child.name) < first or int(child.name) >= stop:
            continue
        manifest = json.loads((child / "manifest.json").read_text())
        rows = manifest["brackets"]
        module = f"AdaptiveZeros{start:06d}"
        if manifest["first"] != start or not rows or start + len(rows) > stop:
            raise ValueError(f"invalid or nonconsecutive slice {child}")
        if (manifest["scale"], manifest["error_scale"], manifest["midpoint_error_checked"]) != (
            adaptive.SCALE, adaptive.ERROR_SCALE, True
        ):
            raise ValueError(f"wrong scale or missing midpoint audit for {child}")
        loss = sum(adaptive.phase_loss(a, b, centered=True) for a, b in rows)
        if loss != manifest["centered_phase_loss"] or manifest["lean_namespace"] != (
            "MertensZeroReplay." + module
        ):
            raise ValueError(f"wrong exact midpoint budget or Lean namespace in {child}")
        artifacts = json.loads((child / "import-arts.json").read_text())
        if imports.keys() & artifacts.keys():
            raise ValueError(f"duplicate certified module in {child}")
        imports.update(artifacts)
        data.append((module, rows[0], rows[-1], len(rows), loss))
        start += len(rows)
    if start != stop:
        raise ValueError(f"only covered requested prefix {first}–{start - 1}")
    return data, imports


def render(name, data):
    errors = [f"AdaptiveError{module[-6:]}" for module, *_ in data]
    lines = ["module", *(f"public import {error}" for error in errors),
             "", "@[expose] public section", "", f"namespace MertensZeroReplay.{name}",
             "", "open BracketError", "open scoped BigOperators", ""]

    def join(lo, hi):
        tag = f"b{lo}_{hi}"
        if lo + 1 == hi:
            module, first, last, length, loss = data[lo]
            rows, proof = f"{module}.rows", f"{module}.certified"
            units = f"{module}.midpoint_error_units"
            head, tail, size = "rfl", "rfl", "rfl"
        else:
            middle = (lo + hi) // 2
            l, lrows, lc, first, left_last, length_l, loss_l = join(lo, middle)
            r, rrows, rc, right_first, last, length_r, loss_r = join(middle, hi)
            if left_last[1] > right_first[0]:
                raise ValueError(f"overlapping batches at join {tag}")
            length, loss = length_l + length_r, loss_l + loss_r
            rows = f"{tag}_rows"
            proof = f"{tag}_certificate"
            lines.extend([
                f"def {rows} : List Bracket := {lrows} ++ {rrows}",
                f"private theorem {proof} : Certificate {rows} :=",
                f"  Certificate.append_of_endpoints {lc} {rc} {l}_tail {r}_head (by decide +kernel)",
            ])
            head = f"by simp [{rows}, List.head?_append, {l}_head]"
            tail = f"by simp [{rows}, List.getLast?_append, {r}_tail]"
            size = f"by simp [{rows}, {l}_length, {r}_length]"
            units = f"by simp only [{rows}, List.map_append, List.sum_append, {l}_units, {r}_units]"
        lines.extend([
            f"private theorem {tag}_head : {rows}.head? = some ⟨{first[0]}, {first[1]}⟩ := {head}",
            f"private theorem {tag}_tail : {rows}.getLast? = some ⟨{last[0]}, {last[1]}⟩ := {tail}",
            f"private theorem {tag}_length : {rows}.length = {length} := {size}",
            f"private theorem {tag}_units : ({rows}.map (units · true)).sum = {loss} := {units}",
            "",
        ])
        return tag, rows, proof, first, last, length, loss

    tag, rows, proof, first, last, length, loss = join(0, len(data))
    lines.append(f"""def rows : List Bracket := {rows}

theorem certified : Certificate rows := {proof}
theorem rows_length : rows.length = {length} := {tag}_length
theorem rows_first : rows.head? = some ⟨{first[0]}, {first[1]}⟩ := {tag}_head
theorem rows_last : rows.getLast? = some ⟨{last[0]}, {last[1]}⟩ := {tag}_tail
theorem midpoint_error_units : (rows.map (units · true)).sum = {loss} := {tag}_units

private theorem lower_pos_of_head {{l : List Bracket}} {{first : Bracket}}
    (c : Certificate l) (h : l.head? = some first) (h0 : 0 < first.lo) :
    ∀ r ∈ l, 0 < r.lo := by
  cases l with
  | nil => simp at h
  | cons head tail =>
    have he : head = first := Option.some.inj h
    subst first
    obtain ⟨γ, hγ, _⟩ := c.contains head (by simp)
    have hhead : head.lo ≤ head.hi := by
      have hh := hγ.1.trans hγ.2
      simp only [Bracket.lower_eq, Bracket.upper_eq] at hh
      exact_mod_cast ((div_lt_div_iff_of_pos_right (by norm_num)).1 hh).le
    intro r mem
    rcases List.mem_cons.mp mem with rfl | hh
    · exact h0
    · exact h0.trans_le (hhead.trans ((List.pairwise_cons.mp c.disjoint).1 r hh))

theorem rows_positive : ∀ r ∈ rows, 0 < r.lo :=
  lower_pos_of_head certified rows_first (by decide +kernel)

theorem midpoint_error (u : ℝ) (hu : |u| ≤ 33) :
    |(∑ i : Fin rows.length, 2 * proxy u (certified.ordinate i)) -
       ∑ i : Fin rows.length, 2 * proxy u (midpoint rows[i])| ≤ ({loss} : ℝ) / 10^15 := by
  have hscale : (errorScale : ℝ) = (10 : ℝ)^15 := by norm_num [errorScale]
  have hloss : (({loss} : ℕ) : ℝ) = ({loss} : ℝ) := by norm_num
  simpa only [midpoint_error_units, hscale, hloss] using
    certificate_midpoint_variation certified rows_positive hu

#print axioms certified
#print axioms rows_length
#print axioms midpoint_error

end MertensZeroReplay.{name}
""")
    return "\n".join(lines), loss


def run(args):
    out = args.out.resolve()
    data, imports = batches(out, args.first, args.count)
    name = "MertensFullAdaptiveZeros" if (args.first, args.count) == (1, 65536) else (
        f"MertensJoinedZeros{args.first:06d}_{args.count}"
    )
    destination = out / "joined"
    destination.mkdir(exist_ok=True)
    source, target = [destination / (name + suffix) for suffix in (".lean", ".olean")]
    source_text, loss = render(name, data)
    source.write_text(source_text)
    setup = destination / (name + ".setup.json")
    write_json(setup, {"name": name, "isModule": True, "importArts": imports,
                       "dynlibs": [], "plugins": [], "options": {}})
    env = dict(os.environ)
    lake = args.lake.absolute()
    env["PATH"] = str(lake.parent) + os.pathsep + env["PATH"]

    def lake_env(*command):
        return subprocess.check_output([lake, "env", *command], cwd=args.project,
                                       env=env, text=True).strip()

    lean = lake_env("which", "lean")
    common = out / "000001" / "lib"
    if not (common / "BracketError.olean").is_file():
        common = out / f"{args.first:06d}" / "lib"
    env["LEAN_PATH"] = os.pathsep.join((str(common), str(args.zeta_build.resolve()),
                                      lake_env("printenv", "LEAN_PATH")))
    command = [lean, "-j2", "-DmaxRecDepth=20000", "-DmaxHeartbeats=5000000",
               "--root=" + str(destination), "--setup=" + str(setup), "-o", target, source]
    result = subprocess.run(command, cwd=args.project, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    (destination / (name + ".log")).write_text(result.stdout)
    print(result.stdout, end="", flush=True)
    audits = re.findall(r"'(MertensZeroReplay\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
                        result.stdout)
    expected = {f"MertensZeroReplay.{name}.{item}" for item in ("certified", "rows_length", "midpoint_error")}
    if result.returncode or {theorem for theorem, _ in audits} != expected or any(
        {a.strip() for a in audit.split(",")} - adaptive.AXIOMS for _, audit in audits
        if audit
    ):
        raise RuntimeError("global certificate failed to compile or pass its axiom audit")
    imports[name] = [[str(target)]]
    write_json(destination / "import-arts.json", imports)
    write_json(destination / "certificate.json", {"first": args.first, "count": args.count,
        "lean_namespace": "MertensZeroReplay." + name, "centered_phase_loss": loss,
        "error_scale": adaptive.ERROR_SCALE})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--zeta-build", type=Path, required=True)
    parser.add_argument("--first", type=int, default=1)
    parser.add_argument("--count", type=int, default=65536)
    parser.add_argument("--project", type=Path, default=Path(os.environ.get("MERTENS_MATHLIB_DIR", ".")))
    parser.add_argument("--lake", type=Path, default=Path(shutil.which("lake") or "lake"))
    args = parser.parse_args()
    if min(args.first, args.count) <= 0:
        parser.error("positive first index and count required")
    run(args)


if __name__ == "__main__":
    main()
