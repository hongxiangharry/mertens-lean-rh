module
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
