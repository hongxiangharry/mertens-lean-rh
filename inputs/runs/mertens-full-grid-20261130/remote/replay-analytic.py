"""Rebuild the analytic Lean modules in the public module format of the FFT data."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

BASE = Path(__file__).resolve().parents[1]
RUNS = BASE.parent
IMPORT = re.compile(r"^(?P<prefix>(?:(?:public|private|meta) )*)import (?:all )?(?P<name>[\w.]+)[^\n]*$", re.M)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

def audited(report):
    axioms = re.findall(r"depends on axioms: \[([^\]]+)\]", report)
    return not re.search(r"\berror(?:\(|:)|\bsorryAx\b|declaration uses `sorry`", report) and not any(
        {name.strip() for name in audit.split(",")} - AXIOMS for audit in axioms)


def module_text(name, text):
    if re.search(r"^module\s*$", text, re.M):
        return text
    # Export the private data definitions used by public types or by the bodies
    # of exposed definitions. Proof helpers retain their original visibility.
    text = re.sub(r"^(\s*)private (?=(?:noncomputable )?(?:def|abbrev|opaque)\b)",
                  r"\1", text, flags=re.M)
    if name in ("Conjectures.Cuts.Refute381823bab84c203ff962aeb2",
                "Conjectures.Goldbach.ZetaZeroCountExplicit"):
        before = "    · ext; ring\n\nprivate lemma integrableOn_log_div_sq"
        after = "    · ext; ring\n    · simp\n\nprivate lemma integrableOn_log_div_sq"
        if before not in text:
            raise ValueError("unexpected upstream proof for tendsto_antideriv_log_div_sq")
        text = text.replace(before, after, 1)
    if name == "Conjectures.Goldbach.ZetaZeroCountExplicit":
        text = "import Mathlib.Algebra.Order.Floor.Semifield\n" + text
    if name == "Conjectures.Goldbach.RhSchoenfeldPsi":
        for proof in ("toNat_divisor_riemannXi", "riemannXi_ne_zero_of_eq_zero"):
            text = text.replace(f"private lemma {proof}", f"lemma {proof}", 1)
    imports = list(IMPORT.finditer(text))
    if not imports:
        return "module\n@[expose] public section\n" + text
    start, end = imports[0].start(), imports[-1].end()
    header = IMPORT.sub(lambda m: m[0] if m["prefix"] else "public " + m[0], text[start:end])
    return "module\n" + text[:start] + header + "\n@[expose] public section\n" + text[end:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("project", type=Path, help="Goldbach Lean source root")
    parser.add_argument("output", type=Path)
    parser.add_argument("--dependency", action="append", default=[], type=Path)
    parser.add_argument("--import-map", action="append", default=[], type=Path)
    parser.add_argument("targets", nargs="+")
    args = parser.parse_intermixed_args()
    build = args.output.resolve()
    build.mkdir(parents=True, exist_ok=True)
    roots = [p.resolve() for p in args.dependency]
    import_map = {
        artifact.stem: [[str(artifact)]]
        for root in roots
        for artifact in root.glob("*.olean")
        if not artifact.with_suffix(".olean.private").exists()
    }
    for mapping in args.import_map:
        import_map.update(json.loads(mapping.read_text()))
    roots.extend(Path(p) for p in os.environ.get("LEAN_PATH", "").split(os.pathsep) if p)
    environment = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (build / "lib", *roots))))
    sources = {}
    for root in (
        BASE / "fft", BASE / "margins", BASE / "left", BASE / "zeros",
        RUNS / "mertens-adaptive-20261130/fft", RUNS / "mertens-adaptive-20261130/inputs",
        RUNS / "mertens-adaptive-20261130/zeros", RUNS / "mertens-adaptive-20261130/left",
        RUNS / "mertens-kernel-20261130/phases", RUNS / "mertens-kernel-20261130/zeros",
        RUNS / "mertens-theta-followup-20261130/fourier", RUNS / "mertens-buthe-20261129",
    ):
        sources.update((p.stem, p) for p in root.glob("*.lean"))
    formal = RUNS / "mertens-theta-followup-20261130/formal"
    done = set()
    visiting = set()

    def replay(name):
        if name in done:
            return
        if name in import_map:
            return
        relative = Path(*name.split("."))
        lean_file = relative.with_suffix(".lean")
        target = build / "lib" / relative.with_suffix(".olean")
        source = sources.get(name)
        if name.startswith("Conjectures.") or name.startswith("ResearchSupport"):
            source = next((root / lean_file for root in (formal, args.project)
                           if (root / lean_file).is_file()), None)
        if source is None:
            return
        if any((root / relative.with_suffix(".olean.private")).is_file() for root in roots):
            return
        if name in visiting:
            raise RuntimeError(f"recursive Lean import: {name}")
        visiting.add(name)
        text = source.read_text()
        deps = [imported["name"] for imported in IMPORT.finditer(text)]
        for dependency in deps:
            replay(dependency)
        staged = build / "src" / lean_file
        staged.parent.mkdir(parents=True, exist_ok=True)
        target.parent.mkdir(parents=True, exist_ok=True)
        staged_text = module_text(name, text)
        log = build / "logs" / relative.with_suffix(".log")
        log.parent.mkdir(parents=True, exist_ok=True)
        required_time = staged.stat().st_mtime_ns if staged.is_file() else 0
        for dependency in deps:
            relative_object = Path(*dependency.split(".")).with_suffix(".olean")
            artifact = next((root / relative_object for root in (build / "lib", *roots)
                             if (root / relative_object).is_file()), None)
            if artifact:
                required_time = max(required_time, artifact.stat().st_mtime_ns)
        if (target.is_file() and staged.is_file() and log.is_file()
                and target.stat().st_mtime_ns >= required_time
                and staged.read_text() == staged_text and audited(log.read_text())):
            print(f"Reusing {name}", flush=True)
            visiting.remove(name)
            done.add(name)
            return
        staged.write_text(staged_text)
        setup = staged.with_suffix(".setup.json")
        setup.write_text(json.dumps({"name": name, "isModule": True,
                                     "importArts": import_map, "plugins": [],
                                     "dynlibs": [], "options": {}}))
        print(f"Replaying {name}", flush=True)
        with log.open("w") as file:
            result = subprocess.run([args.lean.resolve(), "-j1", f"--root={build / 'src'}",
                                     f"--setup={setup}",
                                     "-o", target, staged], env=environment,
                                    stdout=file, stderr=subprocess.STDOUT)
        report = log.read_text()
        print(report, end="", flush=True)
        if result.returncode or not audited(report):
            raise RuntimeError(f"{name} failed. See {log}.")
        visiting.remove(name)
        done.add(name)

    for name in args.targets:
        replay(name)
        if not (build / "lib" / Path(*name.split(".")).with_suffix(".olean")).is_file():
            raise RuntimeError(f"No generated analytic module for {name}")


if __name__ == "__main__":
    main()
