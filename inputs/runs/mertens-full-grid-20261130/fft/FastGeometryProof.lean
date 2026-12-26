import FastGeometry
import FastFFTBridge

namespace MertensFullGrid.Fast
open MertensAdaptive

theorem geometry_scale : geometry.scale = 2^60 := rfl
theorem geometry_levels : geometry.levels = 9 := rfl

private def scanFixed (step : Fixed → Fixed) : ℕ → Fixed → List Fixed
  | 0, start => [start]
  | n+1, start => start :: scanFixed step n (step start)

private theorem scanl_replicate_eq (step : Fixed → Fixed) (n : ℕ) (start : Fixed) :
    (List.replicate n ()).scanl (fun acc _ => step acc) start = scanFixed step n start := by
  induction n generalizing start with
  | zero => simp [scanFixed]
  | succ n ih => simp only [List.replicate_succ, List.scanl_cons, scanFixed, ih]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry_twiddle (l : ℕ) (hl : l < geometry.levels) :
    (geometry.twiddle l).map asFixed =
      ((twiddles geometry.scale geometry.levels).map Array.toList).getD l [] := by
  have hp : l < ((twiddles geometry.scale geometry.levels).map Array.toList).size := by
    simpa only [twiddles, Array.size_map, Array.size_ofFn] using hl
  rw [← Array.getElem_eq_getD (h := hp) []]
  simp only [Array.getElem_map, twiddles, Array.getElem_ofFn, twiddleArray,
    List.toList_toArray, scanl_replicate_eq]
  rw [geometry_levels] at hl
  interval_cases l <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem geometry_crossSeed :
    asFixed (unpack geometry.crossSeed) =
      fixedTwiddleSeed geometry.scale (2*geometry.levels-1) := by
  decide +kernel

#print axioms geometry_twiddle
#print axioms geometry_crossSeed
end MertensFullGrid.Fast
