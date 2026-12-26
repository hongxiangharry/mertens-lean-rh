"""Reindex the checked Horner packet by second-pass FFT frequency lanes."""

import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
WIDTH = 8 * 16  # Seven signed int128 coefficients, then the signed int128 cap.
MIDPOINT_CELLS = 125242


def _default_toolchain():
    lean_env = os.environ.get("MERTENS_LEAN_BIN")
    lean = (shutil.which(lean_env) or lean_env) if lean_env else shutil.which("lean")
    return Path(os.path.abspath(os.path.expanduser(lean))).parent if lean else Path(".")


TOOLCHAIN = _default_toolchain()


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


LANE_WIDTH = 512
BLOCK_WIDTH = 128
LANES_PER_MODULE = 8


def unpack(content):
    words, caps = [], []
    for i in range(MIDPOINT_CELLS):
        offset = i * WIDTH
        fields = [
            int.from_bytes(content[offset+j:offset+j+16], "little", signed=True)
            for j in range(0, WIDTH, 16)
        ]
        if any(not -(1 << 64) <= value < 1 << 64 for value in fields):
            raise ValueError(f"field outside signed 65 bits in row {i}")
        word = i
        for value in reversed(fields):
            word = (word << 65) | (value + (1 << 64))
        words.append(word)
        if i % BLOCK_WIDTH == 0:
            caps.append(fields[-1])
        elif caps[-1] != fields[-1]:
            raise ValueError(f"inconsistent block cap in row {i}")
    return words, caps


def cap_source(caps):
    lanes = []
    for q in range(4):
        values = ",\n".join(f"  ({cap})" for cap in caps[q::4])
        lanes.append(f"def classCaps{q} : List Int := [\n{values}\n]")
    return ("import LaneHorner\nnamespace MertensFullGrid\n\n"
            + "\n\n".join(lanes)
            + "\n\ndef classCaps : Nat → List Int\n"
            + "".join(f"  | {q} => classCaps{q}\n" for q in range(4))
            + "  | _ => []\n\nend MertensFullGrid\n")


def lane_source(words, first, stop):
    parts = ["import HornerCapsLiterals", "namespace MertensFullGrid",
             "set_option maxRecDepth 100000", "set_option maxHeartbeats 0"]
    for r in range(first, stop):
        literals = ",\n".join(f"  {w:#x}" for w in words[r::LANE_WIDTH])
        parts.append(f"""namespace HornerLane{r:03d}

def words : List Nat := [
{literals}
]

theorem checks : laneCheck {r} 0 words (classCaps ({r}/blockWidth)) = true := by
  decide +kernel

def certified : CheckedLane classCaps {r} :=
  ⟨words, by decide +kernel, checks⟩

#print axioms checks
end HornerLane{r:03d}
""")
    parts.append("end MertensFullGrid")
    return "\n\n".join(parts) + "\n"



def master_source():
    imports = "\n".join(f"import HornerPacket{r:03d}"
                        for r in range(0, LANE_WIDTH, LANES_PER_MODULE))
    packs = ",\n".join(f"  ⟨{r}, HornerLane{r:03d}.certified⟩" for r in range(LANE_WIDTH))
    return f"""{imports}

namespace MertensFullGrid
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def packets : List (Σ r : Nat, CheckedLane classCaps r) := [
{packs}
]

theorem packetKeys : packets.map Sigma.fst = List.range 512 := by
  decide +kernel

theorem packetCount : packets.length = 512 := by
  have h := congrArg List.length packetKeys
  simpa using h

#print axioms packetKeys
end MertensFullGrid
"""

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--bin", type=Path, default=TOOLCHAIN)
    parser.add_argument("--jobs", type=int, default=1)
    parser.add_argument("--assemble-only", action="store_true")
    parser.add_argument("--module", action="store_true",
                        help="Expose packet definitions to Lean's module-based FFT checker")
    args = parser.parse_args()
    content = args.packet.read_bytes()
    if len(content) != MIDPOINT_CELLS * WIDTH or args.jobs < 1:
        parser.error("invalid midpoint-grid packet or worker count")
    print(f"packet SHA256 {sha256(content).hexdigest()}", flush=True)
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=str(output))
    lean = args.bin.resolve() / "lean"
    words, caps = unpack(content)

    def build(name, source, module_root):
        proof = output / f"{name}.olean"
        if args.module:
            imports, body = [], []
            for line in source.read_text().splitlines():
                if line.startswith("import "):
                    imports.append("public " + line)
                else:
                    body.append(line)
            with TemporaryDirectory(prefix="mertens-horner-module-") as tmp:
                root = Path(tmp).resolve()
                modular = root / f"{name}.lean"
                modular.write_text("\n".join(["module", *imports, "@[expose] public section",
                                                *body, ""]))
                report = run_checked([lean, "-j1", f"--root={root}", "-o", proof, modular], env)
        else:
            report = run_checked([lean, "-j1", f"--root={module_root}", "-o", proof, source], env)
        if report:
            print(report, flush=True)

    if not args.assemble_only:
        for name in ("HornerBasics", "LaneHorner"):
            build(name, HERE / f"{name}.lean", HERE)
        cap_file = output / "HornerCapsLiterals.lean"
        cap_file.write_text(cap_source(caps))
        build(cap_file.stem, cap_file, output)

        def run_batch(first):
            name = f"HornerPacket{first:03d}"
            source = output / f"{name}.lean"
            source.write_text(lane_source(words, first, first+LANES_PER_MODULE))
            build(name, source, output)
            source.unlink()
            print(f"{name}: {LANES_PER_MODULE} lanes verified", flush=True)

        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for _ in pool.map(run_batch, range(0, LANE_WIDTH, LANES_PER_MODULE)):
                pass
    master = output / "HornerPackets.lean"
    master.write_text(master_source())
    build(master.stem, master, output)
    master.unlink()
    print(f"all {LANE_WIDTH} lanes and {MIDPOINT_CELLS} cells verified", flush=True)


if __name__ == "__main__":
    main()
