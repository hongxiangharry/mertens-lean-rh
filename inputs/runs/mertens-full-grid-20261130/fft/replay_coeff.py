"""Compare a kernel-evaluable phase polynomial with the actual FFT input bins."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from math import factorial
import os
from pathlib import Path
import re
from struct import Struct
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "margins"))
from midpoints import read_chunks

SCALE = 1 << 60
DENOMINATOR = 200_000_000
ORIGIN = 36_685_852_039_584_984_788
HALF_PI = 1_811_004_864_519_280_711
NUM_BINS = 16_400
FFT_LENGTH = 262_144
PAIR = Struct("<qq")


def _zip_strict(*iterables):
    seqs = [s if hasattr(s, "__len__") else list(s) for s in iterables]
    if len({len(s) for s in seqs}) > 1:
        raise ValueError("zip() argument length mismatch")
    return zip(*seqs)


def rotate(q, z):
    a, b = z
    return ((a, b), (-b, a), (-a, -b), (b, -a))[q % 4]


def proposals(gamma):
    m = (gamma * SCALE + DENOMINATOR * HALF_PI) // (DENOMINATOR * 2 * HALF_PI)
    large_phase = gamma * ORIGIN // DENOMINATOR - m * HALF_PI
    q = (large_phase + HALF_PI // 2) // HALF_PI
    u = large_phase - q * HALF_PI
    r = gamma * SCALE // DENOMINATOR - m * 2 * HALF_PI
    if not (DENOMINATOR <= gamma <= 52_000 * DENOMINATOR
            and 0 <= m < NUM_BINS and 0 <= q < 2_000_000
            and abs(u) <= SCALE and abs(r) <= 1_570_797 * SCALE // 1_000_000):
        raise ValueError(f"row fails arithmetic guard at {gamma}")
    re, im = 0, 0
    for j in range(12):
        a, b = rotate(j + q, (u**j * SCALE // (SCALE**j * factorial(j)), 0))
        re, im = re + a, im + b
    moments = []
    for p in range(7):
        a, b = rotate(p, (re, im))
        num = 2 * DENOMINATOR * r**p
        den = gamma * SCALE**p * factorial(p)
        moments.append((a * num // den, b * num // den))
    return m, gamma | (m << 44) | (q << 59), moments


def assemble(directory, input_folder):
    vectors = [list(PAIR.iter_unpack((input_folder / f"moment{p}.bin").read_bytes()))
               for p in range(7)]
    for p, vec in enumerate(vectors):
        if len(vec) != FFT_LENGTH or any(a or b for a, b in vec[NUM_BINS:]):
            raise ValueError(f"invalid data outside the active bins of degree {p}")
    bins = [[] for _ in range(NUM_BINS)]
    sums = [[(0, 0) for _ in range(NUM_BINS)] for _ in range(7)]
    for lo, hi in read_chunks(directory):
        index, word, coeff = proposals(lo + hi)
        bins[index].append(word)
        for p, (a, b) in enumerate(coeff):
            x, y = sums[p][index]
            sums[p][index] = x+a, y+b
    worst = 0
    for p, vec in enumerate(vectors):
        for (a, b), (x, y) in _zip_strict(vec[:NUM_BINS], sums[p]):
            worst = max(worst, abs(a-x) + abs(b-y))
    if worst > SCALE // 1_000_000:
        raise ValueError(f"ingress proxy differs from the FFT data by {worst}/{SCALE}")
    print(f"{sum(map(len, bins))} rows, {NUM_BINS} bins; maximum proposed L1 difference {worst}/{SCALE}",
          flush=True)
    return bins, vectors


def render(first, stop, bins, vectors):
    parts = ["module\npublic import CoeffBasics\n@[expose] public section",
             f"namespace MertensFullGrid.Coeff.Run{first:05d}",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
    encoded = []
    for j in range(first, stop):
        rows = ", ".join(f"{w:#x}" for w in bins[j])
        values = ", ".join(f"(({x}), ({y}))" for x, y in (v[j] for v in vectors))
        encoded.append(f"  ([{rows}], [{values}])")
    parts.append("def records : List (List Nat × List Pair) := [\n"
                 + ",\n".join(encoded) + "\n]")
    parts.append(f"""theorem length_eq : records.length = {stop-first} := by decide +kernel
theorem rows_ok : ((records.zipIdx {first}).all fun p => bucketGuard p.2 p.1.1) = true := by
  decide +kernel
theorem moments_ok : (records.all fun row =>
    decide (row.2.length = 7) && (row.2.zipIdx).all fun p => momentGuard row.1 p.2 p.1) = true := by
  decide +kernel
#print axioms length_eq
#print axioms rows_ok
#print axioms moments_ok
end MertensFullGrid.Coeff.Run{first:05d}
""")
    return "\n\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("fft_inputs", type=Path)
    parser.add_argument("lean", type=Path)
    parser.add_argument("imports", type=Path)
    parser.add_argument("--out", type=Path, help="keep only the compiled proof shards here")
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--stop", type=int, default=NUM_BINS)
    parser.add_argument("--chunk", type=int, default=64)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    if not (0 <= args.first < args.stop <= NUM_BINS and args.chunk > 0 and args.jobs > 0):
        parser.error("invalid bin interval, batch or worker count")
    bins, vectors = assemble(args.directory, args.fft_inputs)
    if args.out:
        args.out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(args.imports.resolve()))
    checker_digest = sha256((HERE / "CoeffBasics.lean").read_bytes()).hexdigest()

    def run(first):
        stop = min(first+args.chunk, args.stop)
        name = f"CoeffRows{first:05d}"
        source_text = render(first, stop, bins, vectors)
        digest = sha256((checker_digest+source_text).encode()).hexdigest()
        receipt = args.out / f"{name}.sha256" if args.out else None
        if receipt and receipt.is_file() and receipt.read_text().strip() == digest and (
                args.out / f"{name}.olean").is_file():
            return f"[{first},{stop}) reused after input digest check."
        with TemporaryDirectory(prefix="mertens-coeff-") as tmp:
            root = Path(tmp).resolve()
            source = root / f"{name}.lean"
            source.write_text(source_text)
            output = ["-o", str(args.out.resolve() / f"{name}.olean")] if args.out else []
            result = subprocess.run([args.lean.resolve(), "-j1", f"--root={root}", *output, source],
                                    env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if result.returncode or "sorryAx" in result.stdout or not all(
                f".{name}'" in result.stdout for name in ("length_eq", "rows_ok", "moments_ok")):
            raise RuntimeError(f"{name}: {result.stdout}")
        declarations = re.findall(r"depends on axioms: \[([^\]]*)\]", result.stdout)
        if any(set(row.split(", ")) - {"propext", "Classical.choice", "Quot.sound"} for row in declarations):
            raise RuntimeError(f"{name}: {result.stdout}")
        if receipt:
            # Downstream uses the module's public declarations. Keep the small
            # ordinary sidecars for CoeffBasics, whose definitions are shared.
            for suffix in (".olean.private", ".olean.server", ".ir", ".ir.sig"):
                (args.out / f"{name}{suffix}").unlink(missing_ok=True)
            pending = receipt.with_suffix(".tmp")
            pending.write_text(digest + "\n")
            pending.replace(receipt)
        return f"[{first},{stop}) verified.\n{result.stdout.strip()}"

    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for report in pool.map(run, range(args.first, args.stop, args.chunk)):
            print(report, flush=True)


if __name__ == "__main__":
    main()
