import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

namespace MertensFullGrid.TiltedKernel

private theorem log_two_screen : Real.log 2 ≤ 0.6931471807 := by
  have h := (abs_le.mp Real.log_two_near_10).2
  linarith only [h]

private theorem log_scaled_screen : Real.log 180241.4864 ≤ 12.1020529 := by
  let z : ℝ := 1 - 180241.4864 / (2:ℝ)^18
  have hz : |z| < 1 := by norm_num [z, abs_of_nonneg]
  have hgeom : |z|^(16+1)/(1-|z|) ≤ (1:ℝ)/10^8 := by
    norm_num [z, abs_of_nonneg]
  have hr : (180241.4864 : ℝ) = 2^18*(1-z) := by norm_num [z]
  have hp : 0 < 1-z := sub_pos.mpr ((le_abs_self _).trans_lt hz)
  have hh := (abs_le.mp ((Real.abs_log_sub_add_sum_range_le hz 16).trans hgeom)).2
  have hn : 18*(0.6931471807:ℝ) -
      (∑ k ∈ Finset.range 16, z^(k+1)/((k:ℝ)+1)) + 1/10^8 ≤ 12.1020529 := by
    norm_num [z, Finset.sum_range_succ]
  conv_lhs => rw [hr, Real.log_mul (by positivity) hp.ne', Real.log_pow]
  norm_num
  linarith only [log_two_screen, hh, hn]

theorem log_screen : Real.log 1132490.659 ≤ 14.1 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1132490.659)
    (by norm_num : (1132490.659:ℝ) ≤ 2^20*(11/10))
  rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 11/10)
  norm_num at h hh
  linarith only [h, hh, log_two_screen]

theorem log_screen_scaled : Real.log (1132490.659/(2*Real.pi)) ≤ 12.1020529 := by
  have hq : (1132490.659:ℝ)/(2*Real.pi) ≤ 180241.4864 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [Real.pi_gt_d20]
  exact (Real.log_le_log (by positivity) hq).trans log_scaled_screen

/-- At the screened height the explicit zero-count bound leaves room for at
most seven more positive zeros, counted with multiplicity, than the candidate list. -/
theorem screen_count_scalar :
    let T : ℝ := 1132490.659
    let q := T/(2*Real.pi)
    q*(Real.log q-1) + 7/8 + ((1/5)*Real.log T + 5) < 2001060 := by
  dsimp only
  let q : ℝ := 1132490.659/(2*Real.pi)
  have hq : q ≤ 180241.4864 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [Real.pi_gt_d20]
  have hqpos : 0 < q := by unfold q; positivity
  have hh := (Real.log_le_log hqpos hq).trans log_scaled_screen
  have hu : q*(Real.log q-1) ≤ 180241.4864 * (12.1020529-1) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hh 1) hqpos.le).trans
      (mul_le_mul_of_nonneg_right hq (by norm_num))
  change q*(Real.log q-1) + 7/8 + ((1/5)*Real.log 1132490.659 + 5) < 2001060
  linarith only [hu, log_screen]

#print axioms screen_count_scalar
#print axioms log_screen_scaled

end MertensFullGrid.TiltedKernel
