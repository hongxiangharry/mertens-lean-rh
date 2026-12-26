#!/usr/bin/env python3
"""Generate LeftGeometry.lean (levels 10 and 11 at scale 2^60) and LeftGeometryProof.lean."""

from __future__ import annotations

import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "fft"))
from replay_fast import FIXED, list_expr, powers, twiddle_seeds, word


def make_geom_expr(levels: int) -> str:
    seeds = list(twiddle_seeds(2 * levels))
    tw = [powers(seeds[l], 1 << l) for l in range(levels)]
    tables = list_expr(list_expr(map(word, row)) for row in tw)
    return f"⟨{FIXED}, {levels}, {tables}, {word(seeds[-1])}⟩"


def main() -> int:
    geom_lean = f"""module
public import FastFFT
@[expose] public section
namespace MertensFullGrid.LeftCert

open MertensFullGrid.Fast

set_option maxRecDepth 200000 in
def leftGeom10 : Geometry := {make_geom_expr(10)}

set_option maxRecDepth 200000 in
def leftGeom11 : Geometry := {make_geom_expr(11)}

end MertensFullGrid.LeftCert
"""
    (HERE / "LeftGeometry.lean").write_text(geom_lean)

    proof_lean = """module
public import LeftGeometry
public import FastFFTBridge
@[expose] public section

namespace MertensFullGrid.LeftCert

open MertensAdaptive MertensFullGrid.Fast

theorem leftGeom10_scale : leftGeom10.scale = 2^60 := rfl
theorem leftGeom10_levels : leftGeom10.levels = 10 := rfl
theorem leftGeom11_scale : leftGeom11.scale = 2^60 := rfl
theorem leftGeom11_levels : leftGeom11.levels = 11 := rfl

private def scanFixed (step : Fixed → Fixed) : ℕ → Fixed → List Fixed
  | 0, start => [start]
  | n+1, start => start :: scanFixed step n (step start)

private theorem scanl_replicate_eq (step : Fixed → Fixed) (n : ℕ) (start : Fixed) :
    (List.replicate n ()).scanl (fun acc _ => step acc) start = scanFixed step n start := by
  induction n generalizing start with
  | zero => simp [scanFixed]
  | succ n ih => simp only [List.replicate_succ, List.scanl_cons, scanFixed, ih]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem leftGeom10_twiddle (l : ℕ) (hl : l < leftGeom10.levels) :
    (leftGeom10.twiddle l).map asFixed =
      ((twiddles leftGeom10.scale leftGeom10.levels).map Array.toList).getD l [] := by
  have hp : l < ((twiddles leftGeom10.scale leftGeom10.levels).map Array.toList).size := by
    simpa only [twiddles, Array.size_map, Array.size_ofFn] using hl
  rw [← Array.getElem_eq_getD (h := hp) []]
  simp only [Array.getElem_map, twiddles, Array.getElem_ofFn, twiddleArray,
    List.toList_toArray, scanl_replicate_eq]
  rw [leftGeom10_levels] at hl
  interval_cases l <;> decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem leftGeom10_crossSeed :
    asFixed (unpack leftGeom10.crossSeed) =
      fixedTwiddleSeed leftGeom10.scale (2*leftGeom10.levels-1) := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem leftGeom11_twiddle (l : ℕ) (hl : l < leftGeom11.levels) :
    (leftGeom11.twiddle l).map asFixed =
      ((twiddles leftGeom11.scale leftGeom11.levels).map Array.toList).getD l [] := by
  have hp : l < ((twiddles leftGeom11.scale leftGeom11.levels).map Array.toList).size := by
    simpa only [twiddles, Array.size_map, Array.size_ofFn] using hl
  rw [← Array.getElem_eq_getD (h := hp) []]
  simp only [Array.getElem_map, twiddles, Array.getElem_ofFn, twiddleArray,
    List.toList_toArray, scanl_replicate_eq]
  rw [leftGeom11_levels] at hl
  interval_cases l <;> decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem leftGeom11_crossSeed :
    asFixed (unpack leftGeom11.crossSeed) =
      fixedTwiddleSeed leftGeom11.scale (2*leftGeom11.levels-1) := by
  decide +kernel

#print axioms leftGeom10_twiddle
#print axioms leftGeom10_crossSeed
#print axioms leftGeom11_twiddle
#print axioms leftGeom11_crossSeed

end MertensFullGrid.LeftCert
"""
    (HERE / "LeftGeometryProof.lean").write_text(proof_lean)
    print("Generated LeftGeometry.lean and LeftGeometryProof.lean")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
