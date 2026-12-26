"""Certify that the FFT columns read the checked coefficients for all bins."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

from replay_fast import HERE, WIDTH, build_lean, header, list_expr


def offset_lemmas(starts, stride, stop):
    return ", ".join(
        f"(show ({start} : Nat) + {min(stride, stop-start)} = {min(start+stride, stop)} from rfl)"
        for start in starts
    )


def coefficient_data():
    starts = range(0, 16400, 128)
    imports = [f"CoeffRows{start:05d}" for start in starts]
    chunks = [f"Coeff.Run{start:05d}.records" for start in starts]
    lengths = ", ".join(f"Coeff.Run{start:05d}.length_eq" for start in starts)
    rows_ok = ", ".join(f"Coeff.Run{start:05d}.rows_ok" for start in starts)
    moments_ok = ", ".join(f"Coeff.Run{start:05d}.moments_ok" for start in starts)
    return header(["FastFFTLink", *imports], "Coefficients") + f"""
def chunks : List (List CoeffRecord) := {list_expr(chunks)}

theorem shape : chunks.map List.length = List.replicate 128 128 ++ [16] := by
  simp only [chunks, List.map_cons, List.map_nil, {lengths}]
  decide +kernel

theorem size : chunks.flatten.length = 16400 := by
  simp only [chunks, List.flatten_cons, List.flatten_nil, List.length_append,
    List.length_nil, {lengths}] <;> decide +kernel

def midpointCodes : List Nat :=
  (chunks.flatten.flatMap Prod.fst).map Coeff.gammaCode

theorem tags :
    (chunks.flatten.zipIdx.all (fun (row, k) => Coeff.bucketGuard k row.1)) = true := by
  simp only [chunks, List.flatten_cons, List.flatten_nil, List.zipIdx_append, List.all_append,
    {lengths}, {offset_lemmas(starts, 128, 16400)}, {rows_ok},
    Bool.true_and, List.zipIdx_nil, List.all_nil]

theorem moments : chunks.flatten.all (fun row => decide (row.2.length = 7) &&
    row.2.zipIdx.all (fun (c, p) => Coeff.momentGuard row.1 p c)) = true := by
  simp only [chunks, List.flatten_cons, List.flatten_nil, List.all_append,
    {moments_ok}, Bool.true_and, List.all_nil]

#print axioms shape
#print axioms size
#print axioms tags
#print axioms moments
end MertensFullGrid.Fast.Coefficients
"""


def batch_source(p, start, name, col):
    return header(["FFTCoefficientData", col], name) + f"""
theorem agrees :
    columnsAgree Coefficients.chunks {p} {start} {col}.records = true := by
  decide +kernel
#print axioms agrees
end MertensFullGrid.Fast.{name}
"""


def degree_source(p, starts, stride, name):
    columns = f"FFTColumns{p}"
    groups = [f"FFTInput{p}_{start:03}" for start in starts]
    checks = ", ".join(f"{group}.agrees" for group in groups)
    sizes = ", ".join(f"{columns}_{start:03}.records_size" for start in starts)
    return header([columns, *groups], name) + f"""
theorem agrees : columnsAgree Coefficients.chunks {p} 0 {columns}.records = true := by
  simp only [{columns}.records, List.flatten_cons, List.flatten_nil, columnsAgree_append,
    {sizes}, {offset_lemmas(starts, stride, WIDTH)}, {checks}, Bool.true_and, columnsAgree_nil]

theorem coeff_eq {{x : Nat}} (hx : x < 512) (y : Nat) :
    (decode ({columns}.records.getD x default).input).getD y (0,0) =
      ((Coefficients.chunks.flatten.getD (x+512*y) ([],[])).2.getD {p} (0,0)) := by
  have h := columnsAgree_getD agrees (by rw [{columns}.records_size]; exact hx)
  exact columnAgrees_sound (n := 128) (last := 16) (by decide)
    Coefficients.shape (by rw [Coefficients.size]; decide) (by simpa using h) y
#print axioms agrees
#print axioms coeff_eq
end MertensFullGrid.Fast.{name}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", type=Path)
    parser.add_argument("fft", type=Path)
    parser.add_argument("coefficients", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--degree", type=int, choices=range(7), action="append")
    parser.add_argument("--batch", type=int, default=8)
    parser.add_argument("--jobs", type=int, default=2)
    args = parser.parse_args()
    if not 1 <= args.batch <= WIDTH or args.jobs < 1:
        parser.error("invalid batch size or worker count")
    build = args.output.resolve()
    build.mkdir(parents=True, exist_ok=True)
    starts = list(range(0, WIDTH, args.batch))
    with TemporaryDirectory(prefix="mertens-coeff-link-") as temp:
        source_root = Path(temp).resolve()

        def emit(name, contents, audits):
            source = source_root / (name + ".lean")
            source.write_text(contents)
            return build_lean(args.lean.resolve(), source, build, args.fft.resolve(), audits,
                              additional=(args.coefficients.resolve(),))

        emit("FastFFTLink", (HERE / "FastFFTLink.lean").read_text(), 5)
        emit("FFTCoefficientData", coefficient_data(), 4)
        for p in (args.degree or range(7)):
            columns = f"FFTColumns{p}"
            for module in [columns, *(f"{columns}_{x:03}" for x in starts)]:
                if not (args.fft / (module + ".json")).is_file():
                    raise FileNotFoundError(f"FFT column receipt missing: {module}")

            def check(start):
                shard = f"FFTInput{p}_{start:03}"
                emit(shard, batch_source(p, start, shard, f"{columns}_{start:03}"), 1)

            with ThreadPoolExecutor(max_workers=args.jobs) as workers:
                list(workers.map(check, starts))
            name = f"FFTInput{p}"
            emit(name, degree_source(p, starts, args.batch, name), 2)


if __name__ == "__main__":
    main()
