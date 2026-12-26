"""Recompute two-pass FFT blocks in Lean's kernel using only Init arithmetic.

Each output row reads the certified column centers from the same public
modules that checked them. The comparison centers come from the Horner input
packet, and the discrepancy certificate is an exact integer inequality.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from hashlib import sha256
import json
from math import factorial
import os
import shutil
from pathlib import Path
import re
from struct import Struct
import subprocess
from tempfile import TemporaryDirectory
import time


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[2]
LEAN = Path(os.environ.get("MERTENS_LEAN_BIN") or shutil.which("lean") or "lean")
FIXED = 1 << 60
PAIR = Struct("<qq")
ONE = (FIXED, 0)
WIDTH = 512
CELLS = 125242
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def rounded(q):
    x = q * FIXED + Fraction(1, 2)
    return x.numerator // x.denominator


def twiddle_seeds(levels):
    """Same fftPiLo and degree-28 seed polynomial as MertensTwiddle.lean."""
    yield -FIXED, 0
    if levels > 1:
        yield 0, FIXED
    pi_lo = Fraction("3.14159265358979323846")
    for level in range(2, levels):
        q = pi_lo / (1 << level)
        terms = [q**j / factorial(j) for j in range(28)]
        yield (rounded(sum(terms[::4]) - sum(terms[2::4])),
               rounded(sum(terms[1::4]) - sum(terms[3::4])))


def product(w, z):
    a, b = w
    c, d = z
    return ((a*c - b*d) // FIXED, (a*d + b*c) // FIXED)


def powers(seed, count):
    current = ONE
    result = []
    for _ in range(count):
        result.append(current)
        current = product(seed, current)
    return result


def transform(values, twiddles):
    if len(values) == 1:
        return list(values)
    half_level = len(values).bit_length() - 2
    even = transform(values[::2], twiddles)
    odd = transform(values[1::2], twiddles)
    plus, minus = [], []
    for w, a, b in _zip_strict(twiddles[half_level], even, odd):
        br, bi = product(w, b)
        plus.append((a[0] + br, a[1] + bi))
        minus.append((a[0] - br, a[1] - bi))
    return plus + minus


def word(z):
    a, b = z
    offset = 1 << 64
    if not (-offset <= a < offset and -offset <= b < offset):
        raise ValueError(f"out of range at {z}")
    return f"{((a + offset) | ((b + offset) << 65)):#x}"


def list_expr(items, array=False):
    return ("#[" if array else "[") + ",\n".join(items) + "]"


def geometry(tw, seed):
    tables = list_expr(list_expr(map(word, args)) for args in tw)
    return f"""module
public import FastFFT
@[expose] public section
namespace MertensFullGrid.Fast

def geometry : Geometry := ⟨{FIXED}, 9, {tables}, {word(seed)}⟩

end MertensFullGrid.Fast
"""


def header(imports, name):
    return f"""module
{chr(10).join('public import ' + m for m in imports)}
@[expose] public section
namespace MertensFullGrid.Fast.{name}
set_option maxRecDepth 200000
set_option maxHeartbeats 0
"""


def checked_records(imports, name, typename, records, check, tail=""):
    lines = [header(imports, name)]
    for i, record in enumerate(records):
        lines.append(f"def record{i} : {typename} := {record}")
        lines.append(f"theorem check{i} : ({check}) record{i} = true := by decide +kernel")
    all_records = list_expr(f"record{i}" for i in range(len(records)))
    check_proofs = ", ".join(f"check{i}" for i in range(len(records)))
    lines.extend([
        f"def records : List {typename} := {all_records}",
        f"theorem records_size : records.length = {len(records)} := by decide +kernel",
        f"theorem checked : records.all ({check}) = true := by",
        f"  simp only [records, List.all_cons, {check_proofs}, List.all_nil, Bool.and_self]",
        "#print axioms records_size",
        "#print axioms checked",
        tail,
        f"end MertensFullGrid.Fast.{name}",
        "",
    ])
    return "\n".join(lines)


def columns_source(name, inputs, outputs):
    records = [
        "⟨" + list_expr(map(word, raw)) + ",\n" + list_expr(map(word, out), array=True) + "⟩"
        for raw, out in _zip_strict(inputs, outputs)
    ]
    return checked_records(["FastGeometry"], name, "ColumnData", records,
                           "ColumnData.check geometry")


def rows_source(name, columns, j_start, outputs, cap, degree):
    records = [
        f"⟨{j_start+i},\n" + list_expr(map(word, out)) +
        f",\n MertensFullGrid.HornerLane{j_start+i:03}.words.map "
        f"(fun w => MertensFullGrid.signedField w {degree})⟩"
        for i, out in enumerate(outputs)
    ]
    lanes = sorted({8*((j_start+i)//8) for i in range(len(outputs))})
    imports = [columns, *(f"HornerPacket{lane:03}" for lane in lanes)]
    tail = f"""
theorem ordered :
    records.map RowData.index = (List.range {len(outputs)}).map (fun i => {j_start}+i) := by
  decide +kernel
theorem covers : records.all (fun r => decide
    (r.reference.length = ({CELLS} + {WIDTH}-1-r.index)/{WIDTH})) = true := by
  decide +kernel
#print axioms ordered
#print axioms covers
"""
    return checked_records(imports, name, "RowData", records,
                           f"RowData.check geometry {columns}.records {cap}", tail)


def join_columns_source(name, modules):
    groups = list_expr(f"{m}.records" for m, _ in modules)
    simp_names = ", ".join(f"{m}.checked" for m, _ in modules)
    size_names = ", ".join(f"{m}.records_size" for m, _ in modules)
    return header([m for m, _ in modules], name) + f"""
def records : List ColumnData := ({groups} : List (List ColumnData)).flatten
theorem checked : records.all (ColumnData.check geometry) = true := by
  simp only [records, List.flatten_cons, List.flatten_nil, List.all_append, {simp_names},
    List.all_nil, Bool.and_self]
theorem records_size : records.length = {sum(n for _, n in modules)} := by
  simp only [records, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    {size_names}] <;> decide +kernel
#print axioms checked
#print axioms records_size

end MertensFullGrid.Fast.{name}
"""


def join_rows_source(name, columns, modules, degree, cap):
    groups = list_expr(f"{m}.records" for m, _ in modules)
    def simp_names(field):
        return ", ".join(f"{m}.{field}" for m, _ in modules)
    return header([columns, "HornerPackets", *(m for m, _ in modules)], name) + f"""
def records : List RowData := ({groups} : List (List RowData)).flatten

theorem checked : records.all (RowData.check geometry {columns}.records {cap}) = true := by
  simp only [records, List.flatten_cons, List.flatten_nil, List.all_append, {simp_names("checked")},
    List.all_nil, Bool.and_self]

theorem records_size : records.length = 512 := by
  simp only [records, List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil,
    {simp_names("records_size")}] <;> decide +kernel

theorem ordered : records.map RowData.index = List.range 512 := by
  simp only [records, List.flatten_cons, List.flatten_nil, List.map_append, List.map_nil,
    {simp_names("ordered")}] <;> decide +kernel

theorem covers : records.all (fun r => decide
    (r.reference.length = ({CELLS} + {WIDTH}-1-r.index)/{WIDTH})) = true := by
  simp only [records, List.flatten_cons, List.flatten_nil, List.all_append, {simp_names("covers")},
    List.all_nil, Bool.and_self]

theorem references :
    records.map RowData.reference = MertensFullGrid.packets.map (fun packet =>
      packet.2.words.map (fun w => MertensFullGrid.signedField w {degree})) := by
  rfl

#print axioms checked
#print axioms ordered
#print axioms covers
#print axioms references
end MertensFullGrid.Fast.{name}
"""


def matrix_source(cap, moments=7):
    """Build an interface for the leading checked moments, or all seven."""
    if not 1 <= moments <= 7:
        raise ValueError("the matrix must contain a nonempty prefix of the seven moments")
    imports = [m for p in range(moments) for m in (f"FFTColumns{p}", f"FFTRows{p}")]
    lines = [header(imports, "FFTMatrix")]
    for kind, typename in (("columns", "ColumnData"), ("rows", "RowData")):
        group = "FFTColumns" if kind == "columns" else "FFTRows"
        lines.append(f"def {kind} : Nat → List {typename}")
        lines.extend(f"  | {p} => {group}{p}.records" for p in range(moments))
        lines.append("  | _ => []")
    certs = [
        ("columns_size", "(columns p).length = 512", "FFTColumns", "records_size"),
        ("columns_checked", "(columns p).all (ColumnData.check geometry) = true",
         "FFTColumns", "checked"),
        ("rows_size", "(rows p).length = 512", "FFTRows", "records_size"),
        ("rows_checked", f"(rows p).all (RowData.check geometry (columns p) {cap}) = true",
         "FFTRows", "checked"),
        ("rows_ordered", "(rows p).map RowData.index = List.range 512", "FFTRows", "ordered"),
        ("rows_covers", f"""(rows p).all (fun r => decide
          (r.reference.length = ({CELLS} + {WIDTH}-1-r.index)/{WIDTH})) = true""",
         "FFTRows", "covers"),
        ("rows_references", """(rows p).map RowData.reference = MertensFullGrid.packets.map
          (fun packet => packet.2.words.map (fun w => MertensFullGrid.signedField w p))""",
         "FFTRows", "references"),
    ]
    alternatives = " ∨ ".join(f"p = {i}" for i in range(moments))
    rcases = " | ".join("rfl" for _ in range(moments))
    for name, expr, group, theorem in certs:
        lines.append(f"""
theorem {name} {{p : Nat}} (hp : p < {moments}) : {expr} := by
  have h : {alternatives} := by omega
  rcases h with {rcases}""")
        lines.extend(f"  · exact {group}{p}.{theorem}" for p in range(moments))
        lines.append(f"#print axioms {name}")
    lines.append("end MertensFullGrid.Fast.FFTMatrix")
    return "\n".join(lines) + "\n"


def build_lean(lean, source, build, external, audits=None, *, additional=(), import_map=None):
    name = source.stem
    target = build / (name + ".olean")
    receipt = build / (name + ".json")
    source_data = source.read_bytes()
    digest = sha256(source_data).hexdigest()
    previous = None
    if receipt.is_file() and target.is_file():
        previous = json.loads(receipt.read_text())
        if (previous["source_sha256"] == digest
            and previous["public_sha256"] == sha256(target.read_bytes()).hexdigest()):
            return previous
    dependencies = (external, *additional)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (build, *dependencies))))
    setup = build / (name + ".setup.json")
    import_arts = {
        p.stem: [[str(p)]]
        for directory in (*dependencies, build)
        for p in directory.glob("*.olean")
        if p.stem != name and not p.with_suffix(".olean.private").exists()
    }
    if import_map:
        import_arts.update(import_map)
    setup.write_text(json.dumps({"name": name, "isModule": True, "importArts": import_arts, "plugins": [], "dynlibs": [], "options": {}}))
    start = time.monotonic()
    r = subprocess.run(
        [str(lean), "-j1", f"--root={source.parent}", f"--setup={setup}",
         "-o", str(target), str(source)],
        env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )
    took = time.monotonic() - start
    log = build / (name + ".log")
    log.write_text(r.stdout)
    seen = re.findall(r"depends on axioms: \[([^\]]+)\]", r.stdout)
    none = r.stdout.count("does not depend on any axioms")
    if (r.returncode or "sorryAx" in r.stdout
        or any({name.strip() for name in entry.split(",")} - ALLOWED for entry in seen)
        or (audits is not None and len(seen) + none != audits)):
        raise RuntimeError(f"{name} failed. Diagnostics at {log}\n{r.stdout[:5000]}")
    public = target.read_bytes()
    for sidecar in (".olean.private", ".olean.server", ".ir", ".ir.sig"):
        target.with_suffix(sidecar).unlink(missing_ok=True)
    record = {
        "source_sha256": digest,
        "public_sha256": sha256(public).hexdigest(),
        "public_bytes": len(public),
        "time": took,
        "audit": r.stdout,
    }
    pending = receipt.with_suffix(".pending")
    pending.write_text(json.dumps(record, indent=2))
    pending.replace(receipt)
    print(f"{name}: passed in {took:.2f} s, public {len(public)} bytes", flush=True)
    return record


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs", type=Path)
    p.add_argument("horner", type=Path)
    p.add_argument("build", type=Path)
    p.add_argument("--lean", type=Path, default=LEAN)
    p.add_argument("--horner-build", type=Path, default=Path("/tmp/mertens-horner-lanes"))
    p.add_argument("--columns-only", action="store_true")
    p.add_argument("--assemble-only", action="store_true")
    p.add_argument("--jobs", type=int, default=3)
    p.add_argument("--batch", type=int, default=16)
    p.add_argument("--degree", type=int, choices=range(7), action="append")
    p.add_argument("--row-limit", type=int, default=WIDTH, help="only limit exploratory rows")
    p.add_argument("--imag-cap", type=int, default=2**24)
    args = p.parse_args()
    if not (1 <= args.row_limit <= WIDTH and 1 <= args.batch <= WIDTH and args.jobs >= 1):
        p.error("invalid row limit, batch size or job count")
    build = args.build.resolve()
    build.mkdir(parents=True, exist_ok=True)
    horner = args.horner.read_bytes()
    if len(horner) != CELLS*128:
        p.error("unexpected Horner packet length")
    print(f"Horner packet SHA256 {sha256(horner).hexdigest()}", flush=True)
    seeds = list(twiddle_seeds(18))
    tw = [powers(seeds[level], 1 << level) for level in range(9)]
    cross_seeds = powers(seeds[-1], WIDTH)
    with TemporaryDirectory(prefix="mertens-fast-fft-") as temp:
        src = Path(temp).resolve()
        def emit(name, contents, audits):
            source = src / (name + ".lean")
            source.write_text(contents)
            try:
                return build_lean(args.lean, source, build, args.horner_build.resolve(), audits)
            finally:
                source.unlink()
        emit("FastFFT", (HERE / "FastFFT.lean").read_text(), 2)
        emit("FastGeometry", geometry(tw, seeds[-1]), 0)
        degrees = args.degree if args.degree is not None else list(range(7))
        for degree in degrees:
            if args.assemble_only:
                if args.row_limit != WIDTH or args.columns_only:
                    p.error("--assemble-only requires the whole degree")
                name = f"FFTRows{degree}"
                modules = [(f"FFTRows{degree}_{a:03}", min(args.batch, WIDTH-a))
                           for a in range(0, WIDTH, args.batch)]
                missing = [m for m, _ in modules if not (build / (m + ".json")).exists()]
                if missing:
                    raise RuntimeError(f"{len(missing)} missing row receipts for degree {degree}")
                emit(name, join_rows_source(name, f"FFTColumns{degree}", modules,
                                            degree, args.imag_cap), 4)
                continue
            binary = (args.inputs / f"moment{degree}.bin").read_bytes()
            vector = list(PAIR.iter_unpack(binary))
            if len(vector) != WIDTH**2:
                raise ValueError("unexpected moment vector length")
            print(f"Degree {degree} input SHA256 {sha256(binary).hexdigest()}", flush=True)
            inputs = [vector[x::WIDTH] for x in range(WIDTH)]
            outputs = [transform(col, tw) for col in inputs]
            starts = list(range(0, WIDTH, args.batch))
            colModules = [(f"FFTColumns{degree}_{a:03}", min(args.batch, WIDTH-a)) for a in starts]
            def do_col(arg):
                (module, n), start = arg
                return emit(module, columns_source(module, inputs[start:start+n],
                                                   outputs[start:start+n]), 2)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                list(pool.map(do_col, zip(colModules, starts)))
            cols = f"FFTColumns{degree}"
            emit(cols, join_columns_source(cols, colModules), 2)
            if args.columns_only:
                continue
            def do_row(start):
                ys = range(start, min(args.row_limit, start+args.batch))
                rows = []
                for j in ys:
                    factors = powers(cross_seeds[j], WIDTH)
                    rows.append(transform([product(w, col[j])
                                           for w, col in _zip_strict(factors, outputs)], tw))
                name = f"FFTRows{degree}_{start:03}"
                return emit(name, rows_source(name, cols, start, rows, args.imag_cap, degree), 4)
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                list(pool.map(do_row, range(0, args.row_limit, args.batch)))
            print(f"Degree {degree}: {WIDTH} columns, {args.row_limit} rows", flush=True)
        if args.assemble_only and set(degrees) == set(range(7)):
            emit("FFTMatrixData", matrix_source(args.imag_cap), 7)
    print("Requested two-pass arithmetic replay finished", flush=True)


if __name__ == "__main__":
    main()
