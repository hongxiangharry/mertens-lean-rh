#!/usr/bin/env python3
"""Two-level stitch of the 460 audited zero batches (1..2,001,052) using private module imports."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
import glob
import json
import os
import pathlib
import re
import subprocess
import sys


def collect_batches(root: pathlib.Path):
    dirs = []
    for tag in ("000001", "000129", "001025"):
        dirs.append(root / "zeros" / tag)
    for p in sorted(glob.glob(str(root / "left" / "narrow" / "[0-9]*" / "manifest.json"))):
        b = pathlib.Path(p).parent
        if int(b.name) <= 24449:
            dirs.append(b)
    for p in sorted(glob.glob(str(root / "zeros" / "[0-9]*" / "manifest.json"))):
        b = pathlib.Path(p).parent
        if int(b.name) >= 24577:
            dirs.append(b)
    for p in sorted(glob.glob(str(root / "left" / "coverage" / "[0-9]*" / "manifest.json"))):
        b = pathlib.Path(p).parent
        if int(b.name) != 2001017:
            dirs.append(b)

    dirs.sort(key=lambda b: int(b.name))
    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "zeros"))
    from stream import adaptive

    entries = []
    expect = 1
    for b in dirs:
        tag = b.name
        manifest = json.loads((b / "manifest.json").read_text())
        rows = manifest["brackets"]
        module = f"AdaptiveZeros{tag}"
        if manifest["first"] != expect or not rows:
            raise ValueError(f"nonconsecutive batch {b}: first={manifest['first']} expect={expect}")
        if (manifest["scale"], manifest["error_scale"], manifest["midpoint_error_checked"]) != (
            adaptive.SCALE, adaptive.ERROR_SCALE, True
        ):
            raise ValueError(f"wrong scale or missing midpoint audit in {b}")
        loss = sum(adaptive.phase_loss(a, b_, centered=True) for a, b_ in rows)
        if loss != manifest["centered_phase_loss"] or manifest["lean_namespace"] != (
            "MertensZeroReplay." + module
        ):
            raise ValueError(f"wrong midpoint budget or namespace in {b}")
        artifacts = json.loads((b / "import-arts.json").read_text())
        artifacts[f"AdaptiveZeros{tag}"] = [[str(b / "lib" / f"AdaptiveZeros{tag}.olean")]]
        artifacts[f"AdaptiveError{tag}"] = [[str(b / "lib" / f"AdaptiveError{tag}.olean")]]
        entries.append((tag, module, rows, loss, artifacts))
        expect += len(rows)
    if expect != 2_001_053:
        raise ValueError(f"expected 2,001,052 zeros, got {expect - 1}")
    return entries


def render_super(name: str, chunk: list) -> tuple[str, int]:
    lines = ["module"]
    # Publicly import BracketError (via AdaptiveError000001? No, BracketError is public).
    lines.append("public import BracketError")
    for tag, *_ in chunk:
        lines.append(f"import AdaptiveZeros{tag}")
        lines.append(f"import AdaptiveError{tag}")
    lines.extend([
        "", "@[expose] public section", "",
        f"namespace MertensZeroReplay.{name}", "",
        "open BracketError", "open scoped BigOperators",
        "set_option maxRecDepth 200000", "",
    ])
    for tag, module, rows, loss, _ in chunk:
        # Split into 256-element named defs + List.flatten to keep elaboration shallow.
        pnames = []
        for idx, i in enumerate(range(0, len(rows), 256)):
            bstr = ", ".join(f"⟨{a}, {b}⟩" for a, b in rows[i : i + 256])
            pname = f"leaf_{tag}_p{idx}"
            pnames.append(pname)
            lines.append(f"def {pname} : List Bracket := [{bstr}]")
        list_expr = f"[{', '.join(pnames)}].flatten"
        lines.extend([
            f"def leaf_{tag}_rows : List Bracket := {list_expr}",
            f"private theorem leaf_{tag}_eq : leaf_{tag}_rows = {module}.rows := rfl",
            f"private theorem leaf_{tag}_cert : Certificate leaf_{tag}_rows :=",
            f"  leaf_{tag}_eq ▸ {module}.certified",
            f"private theorem leaf_{tag}_head : leaf_{tag}_rows.head? = some ⟨{rows[0][0]}, {rows[0][1]}⟩ := by",
            f"  rw [leaf_{tag}_eq]; rfl",
            f"private theorem leaf_{tag}_tail : leaf_{tag}_rows.getLast? = some ⟨{rows[-1][0]}, {rows[-1][1]}⟩ := by",
            f"  rw [leaf_{tag}_eq]; rfl",
            f"private theorem leaf_{tag}_length : leaf_{tag}_rows.length = {len(rows)} := by",
            f"  rw [leaf_{tag}_eq]; rfl",
            f"private theorem leaf_{tag}_units : (leaf_{tag}_rows.map (units · true)).sum = {loss} := by",
            f"  rw [leaf_{tag}_eq]; rfl",
            "",
        ])

    def join(lo: int, hi: int):
        btag = f"b{lo}_{hi}"
        if lo + 1 == hi:
            tag, _, rows, loss, _ = chunk[lo]
            return (
                f"leaf_{tag}", f"leaf_{tag}_rows", f"leaf_{tag}_cert",
                rows[0], rows[-1], len(rows), loss,
            )
        mid = (lo + hi) // 2
        l, lrows, lc, first, left_last, len_l, loss_l = join(lo, mid)
        r, rrows, rc, right_first, last, len_r, loss_r = join(mid, hi)
        if left_last[1] > right_first[0]:
            raise ValueError(f"overlapping batches at {btag}")
        length, loss = len_l + len_r, loss_l + loss_r
        rname = f"{btag}_rows"
        pname = f"{btag}_cert"
        lines.extend([
            f"def {rname} : List Bracket := {lrows} ++ {rrows}",
            f"private theorem {pname} : Certificate {rname} :=",
            f"  Certificate.append_of_endpoints {lc} {rc} {l}_head_fix {r}_head (by decide +kernel)"
            if False else
            f"  Certificate.append_of_endpoints {lc} {rc} {l}_tail {r}_head (by decide +kernel)",
            f"private theorem {btag}_head : {rname}.head? = some ⟨{first[0]}, {first[1]}⟩ := by",
            f"  simp [{rname}, List.head?_append, {l}_head]",
            f"private theorem {btag}_tail : {rname}.getLast? = some ⟨{last[0]}, {last[1]}⟩ := by",
            f"  simp [{rname}, List.getLast?_append, {r}_tail]",
            f"private theorem {btag}_length : {rname}.length = {length} := by",
            f"  simp [{rname}, {l}_length, {r}_length]",
            f"private theorem {btag}_units : ({rname}.map (units · true)).sum = {loss} := by",
            f"  simp only [{rname}, List.map_append, List.sum_append, {l}_units, {r}_units]",
            "",
        ])
        return btag, rname, pname, first, last, length, loss

    btag, rname, pname, first, last, length, loss = join(0, len(chunk))
    lines.extend([
        f"def rows : List Bracket := {rname}",
        f"theorem certified : Certificate rows := {pname}",
        f"theorem rows_length : rows.length = {length} := {btag}_length",
        f"theorem rows_first : rows.head? = some ⟨{first[0]}, {first[1]}⟩ := {btag}_head",
        f"theorem rows_last : rows.getLast? = some ⟨{last[0]}, {last[1]}⟩ := {btag}_tail",
        f"theorem midpoint_error_units : (rows.map (units · true)).sum = {loss} := {btag}_units",
        f"end MertensZeroReplay.{name}",
        "",
    ])
    return "\n".join(lines), loss


def render_top(name: str, super_data: list) -> tuple[str, int]:
    lines = ["module"]
    for sname, *_ in super_data:
        lines.append(f"public import {sname}")
    lines.extend([
        "", "@[expose] public section", "",
        f"namespace MertensZeroReplay.{name}", "",
        "open BracketError", "open scoped BigOperators", "",
    ])

    def join(lo: int, hi: int):
        btag = f"b{lo}_{hi}"
        if lo + 1 == hi:
            sname, first, last, length, loss = super_data[lo]
            return sname, f"{sname}.rows", f"{sname}.certified", first, last, length, loss, f"{sname}.rows_first", f"{sname}.rows_last", f"{sname}.rows_length", f"{sname}.midpoint_error_units"
        mid = (lo + hi) // 2
        l, lrows, lc, first, left_last, len_l, loss_l, lhead, ltail, llen, lunits = join(lo, mid)
        r, rrows, rc, right_first, last, len_r, loss_r, rhead, rtail, rlen, runits = join(mid, hi)
        if left_last[1] > right_first[0]:
            raise ValueError(f"overlapping super-batches at {btag}")
        length, loss = len_l + len_r, loss_l + loss_r
        rname = f"{btag}_rows"
        pname = f"{btag}_cert"
        lines.extend([
            f"def {rname} : List Bracket := {lrows} ++ {rrows}",
            f"private theorem {pname} : Certificate {rname} :=",
            f"  Certificate.append_of_endpoints {lc} {rc} {ltail} {rhead} (by decide +kernel)",
            f"private theorem {btag}_head : {rname}.head? = some ⟨{first[0]}, {first[1]}⟩ := by",
            f"  simp [{rname}, List.head?_append, {lhead}]",
            f"private theorem {btag}_tail : {rname}.getLast? = some ⟨{last[0]}, {last[1]}⟩ := by",
            f"  simp [{rname}, List.getLast?_append, {rtail}]",
            f"private theorem {btag}_length : {rname}.length = {length} := by",
            f"  simp [{rname}, {llen}, {rlen}]",
            f"private theorem {btag}_units : ({rname}.map (units · true)).sum = {loss} := by",
            f"  simp only [{rname}, List.map_append, List.sum_append, {lunits}, {runits}]",
            "",
        ])
        return btag, rname, pname, first, last, length, loss, f"{btag}_head", f"{btag}_tail", f"{btag}_length", f"{btag}_units"

    btag, rname, pname, first, last, length, loss, head, tail, rlen, runits = join(0, len(super_data))
    lines.extend([
        f"def rows : List Bracket := {rname}",
        f"theorem certified : Certificate rows := {pname}",
        f"theorem rows_length : rows.length = {length} := {rlen}",
        f"theorem rows_first : rows.head? = some ⟨{first[0]}, {first[1]}⟩ := {head}",
        f"theorem rows_last : rows.getLast? = some ⟨{last[0]}, {last[1]}⟩ := {tail}",
        f"theorem midpoint_error_units : (rows.map (units · true)).sum = {loss} := {runits}",
        "",
        "private theorem lower_pos_of_head {l : List Bracket} {first : Bracket}",
        "    (c : Certificate l) (h : l.head? = some first) (h0 : 0 < first.lo) :",
        "    ∀ r ∈ l, 0 < r.lo := by",
        "  cases l with",
        "  | nil => simp at h",
        "  | cons head tail =>",
        "    have he : head = first := Option.some.inj h",
        "    subst first",
        "    obtain ⟨γ, hγ, _⟩ := c.contains head (by simp)",
        "    have hhead : head.lo ≤ head.hi := by",
        "      have hh := hγ.1.trans hγ.2",
        "      simp only [Bracket.lower_eq, Bracket.upper_eq] at hh",
        "      exact_mod_cast ((div_lt_div_iff_of_pos_right (by norm_num)).1 hh).le",
        "    intro r mem",
        "    rcases List.mem_cons.mp mem with rfl | hh",
        "    · exact h0",
        "    · exact h0.trans_le (hhead.trans ((List.pairwise_cons.mp c.disjoint).1 r hh))",
        "",
        "theorem rows_positive : ∀ r ∈ rows, 0 < r.lo :=",
        "  lower_pos_of_head certified rows_first (by decide +kernel)",
        "",
        "theorem midpoint_error (u : ℝ) (hu : |u| ≤ 33) :",
        "    |(∑ i : Fin rows.length, 2 * proxy u (certified.ordinate i)) -",
        f"       ∑ i : Fin rows.length, 2 * proxy u (midpoint rows[i])| ≤ ({loss} : ℝ) / 10^15 := by",
        "  have hscale : (errorScale : ℝ) = (10 : ℝ)^15 := by norm_num [errorScale]",
        f"  have hloss : (({loss} : ℕ) : ℝ) = ({loss} : ℝ) := by norm_num",
        "  simpa only [midpoint_error_units, hscale, hloss] using",
        "    certificate_midpoint_variation certified rows_positive hu",
        "",
        "#print axioms certified",
        "#print axioms rows_length",
        "#print axioms midpoint_error",
        f"end MertensZeroReplay.{name}",
        "",
    ])
    return "\n".join(lines), loss


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True)
    parser.add_argument("--chunks", type=int, default=16)
    parser.add_argument("--workers", type=int, default=8)
    args = parser.parse_args()
    root = args.root.resolve()

    sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "zeros"))
    from stream import adaptive, write_json

    entries = collect_batches(root)
    dest = root / "left" / "joined"
    dest.mkdir(parents=True, exist_ok=True)

    env = dict(os.environ)
    lake = os.environ.get("LAKE_BIN", "lake")
    lean = os.environ.get("LEAN_BIN", "lean")
    project = pathlib.Path(os.environ.get("MERTENS_MATHLIB_DIR", str(root)))
    lake_path = subprocess.check_output([lake, "env", "printenv", "LEAN_PATH"], cwd=project, env=env, text=True).strip()
    common = root / "zeros" / "000001" / "lib"
    zeta_build = root / "zeta-replay-436"
    env["LEAN_PATH"] = os.pathsep.join((str(common), str(zeta_build), lake_path))

    # Split 460 batches into `args.chunks` chunks
    n = len(entries)
    chunk_size = (n + args.chunks - 1) // args.chunks
    chunks = [entries[i : i + chunk_size] for i in range(0, n, chunk_size)]

    def build_super(idx: int, chunk: list):
        sname = f"LeftZeroChunk{idx:02d}"
        src = dest / f"{sname}.lean"
        olean = dest / f"{sname}.olean"
        setup = dest / f"{sname}.setup.json"
        log_path = dest / f"{sname}.log"
        src_text, loss = render_super(sname, chunk)
        src.write_text(src_text)
        imports = {}
        for _, _, _, _, arts in chunk:
            imports.update(arts)
        # Ensure BracketError and MertensZeroReplay are in imports
        imports.setdefault("BracketError", [[str(common / "BracketError.olean")]])
        write_json(setup, {
            "name": sname, "isModule": True, "importArts": imports,
            "dynlibs": [], "plugins": [], "options": {},
        })
        if not olean.is_file():
            cmd = [
                lean, "-DmaxRecDepth=200000", "-DmaxHeartbeats=5000000",
                "--root=" + str(dest), "--setup=" + str(setup), "-o", str(olean), str(src),
            ]
            res = subprocess.run(cmd, cwd=project, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            log_path.write_text(res.stdout)
            if res.returncode != 0:
                raise RuntimeError(f"{sname} failed:\n{res.stdout}")
        first = chunk[0][2][0]
        last = chunk[-1][2][-1]
        length = sum(len(c[2]) for c in chunk)
        print(f"Built {sname} ({len(chunk)} batches, {length} zeros)", flush=True)
        return sname, first, last, length, loss, olean

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        super_results = list(pool.map(lambda p: build_super(*p), enumerate(chunks)))

    super_data = [(s, f, l, ln, ls) for s, f, l, ln, ls, _ in super_results]
    top_imports = {
        "BracketError": [[str(common / "BracketError.olean")]],
        "MertensZeroReplay": [[str(common / "MertensZeroReplay.olean")]],
    }
    # Include public imports from BracketError's setup if available
    be_setup = json.loads((root / "zeros" / "000001" / "src" / "AdaptiveZeros000001.setup.json").read_text())
    for k, v in be_setup["importArts"].items():
        if not k.startswith("AdaptiveZero"):
            top_imports[k] = v
    for s, _, _, _, _, olean in super_results:
        top_imports[s] = [[str(olean)]]

    name = "MertensLeftZeros2001052"
    source = dest / f"{name}.lean"
    target = dest / f"{name}.olean"
    setup = dest / f"{name}.setup.json"
    log_path = dest / f"{name}.log"
    source_text, loss = render_top(name, super_data)
    source.write_text(source_text)
    write_json(setup, {
        "name": name, "isModule": True, "importArts": top_imports,
        "dynlibs": [], "plugins": [], "options": {},
    })
    cmd = [
        lean, "-j4", "-DmaxRecDepth=200000", "-DmaxHeartbeats=5000000",
        "--root=" + str(dest), "--setup=" + str(setup), "-o", str(target), str(source),
    ]
    result = subprocess.run(cmd, cwd=project, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    log_path.write_text(result.stdout)
    print(result.stdout, end="", flush=True)
    audits = re.findall(
        r"'(MertensZeroReplay\.[^']+)' (?:depends on axioms: \[([^\]]+)\]|does not depend on any axioms)",
        result.stdout,
    )
    expected = {f"MertensZeroReplay.{name}.{item}" for item in ("certified", "rows_length", "midpoint_error")}
    if result.returncode or {t for t, _ in audits} != expected or any(
        {a.strip() for a in ax.split(",")} - adaptive.AXIOMS for _, ax in audits if ax
    ):
        raise RuntimeError(f"top stitch failed (rc={result.returncode})")
    top_imports[name] = [[str(target)]]
    write_json(dest / "import-arts.json", top_imports)
    write_json(dest / "certificate.json", {
        "first": 1, "count": 2_001_052, "batches": len(entries),
        "chunks": len(chunks), "lean_namespace": "MertensZeroReplay." + name,
        "centered_phase_loss": loss, "error_scale": adaptive.ERROR_SCALE,
    })
    print(f"SUCCESS: {name} built ({len(chunks)} chunks, {len(entries)} batches, 2001052 zeros, loss={loss})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
