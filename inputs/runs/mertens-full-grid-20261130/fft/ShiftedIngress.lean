import ShiftedGrid
import MertensInputMoments
import Mathlib.Analysis.Complex.ExponentialBounds

namespace MertensFullGrid

open Complex MertensAdaptive MertensAdaptive.Input MertensKernel.Phase

theorem shiftedMoment_drift {ι : Type*} (γ weight : ι → ℝ) (b b' c : ℝ)
    (bin : ι → ℕ) (p : ℕ) (i : ι) :
    ‖shiftedMoment γ weight b c bin p i - shiftedMoment γ weight b' c bin p i‖ ≤
      2 * |γ i*b-γ i*b'| * |weight i| * |γ i-(bin i : ℝ)*Real.pi|^p / (p.factorial : ℝ) := by
  let T : ℂ := ((((γ i-(bin i : ℝ)*Real.pi : ℝ) : ℂ)*I)^p/(p.factorial : ℂ))
  let P := unitPhase (-(bin i : ℝ)*Real.pi*c)
  have h : shiftedMoment γ weight b c bin p i - shiftedMoment γ weight b' c bin p i =
      (weight i : ℂ)*(unitPhase (γ i*b)-unitPhase (γ i*b'))*T*P := by
    unfold shiftedMoment taylorMoment
    dsimp [T, P]
    ring
  rw [h, norm_mul, norm_mul, norm_mul, norm_unitPhase, mul_one, norm_real, Real.norm_eq_abs]
  have hT : ‖T‖ = |γ i-(bin i : ℝ)*Real.pi|^p/(p.factorial : ℝ) := by
    simp only [T, norm_div, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hT, mul_comm |weight i|, ← mul_div_assoc]
  have hmul := mul_le_mul_of_nonneg_right (unitPhase_drift (γ i*b) (γ i*b')) (abs_nonneg (weight i))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right hmul (by positivity)

/-- For a half-period shift in grid coordinates the correction is an exact
quarter-turn, and the earlier rational Taylor input certificate applies. -/
theorem shiftedMoment_at_rational {ι : Type*} (γ : ι → ℝ) (b : ℚ)
    (bin : ι → ℕ) (p : ℕ) (i : ι) :
    shiftedMoment γ (fun i => 2/γ i) (b : ℝ) (1/2) bin p i =
      2 * momentExact (γ i) Real.pi b (bin i) p * star (quarterRat (bin i)).toComplex := by
  have h : unitPhase (-(bin i : ℝ)*Real.pi*(1/2)) =
      star (quarterRat (bin i)).toComplex := by
    rw [quarterRat_correct]
    have h₁ : unitPhase ((bin i : ℝ)*Real.pi*(1/2)) = I^bin i := by
      rw [show (bin i : ℝ)*Real.pi*(1/2) = (bin i : ℝ)*(Real.pi/2) by ring]
      unfold unitPhase
      rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
    rw [← h₁, show -(bin i : ℝ)*Real.pi*(1/2) = -((bin i : ℝ)*Real.pi*(1/2)) by ring]
    let u := (bin i : ℝ)*Real.pi*(1/2)
    change Complex.exp ((↑(-u) : ℂ)*I) =
      (starRingEnd ℂ) (Complex.exp ((u : ℂ)*I))
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  unfold shiftedMoment taylorMoment momentExact
  rw [h]
  push_cast
  ring

def anchorArgument : ℚ := 1 - 40000000000000/(2^45 : ℚ)

/-- Rational log center shared by all middle-band coefficients. -/
def anchorLogCenter : ℚ :=
  45*(287209/414355) -
    ∑ k ∈ Finset.range 12, anchorArgument^(k+1)/((k : ℚ)+1)

theorem anchorLogCenter_error :
    |Real.log 40000000000000 - (anchorLogCenter : ℝ)| ≤ 1/10^8 := by
  let z := (anchorArgument : ℝ)
  have hz : |z| < 1 := by norm_num [z, anchorArgument]
  have hgeom : |z|^(12+1)/(1-|z|) ≤ (1 : ℝ)/10^9 := by norm_num [z, anchorArgument]
  have harg : (40000000000000 : ℝ) = (2 : ℝ)^45*(1-z) := by norm_num [z, anchorArgument]
  have hp : 0 < 1-z := sub_pos.mpr ((le_abs_self _).trans_lt hz)
  have hh := (Real.abs_log_sub_add_sum_range_le hz 12).trans hgeom
  have htwo := Real.log_two_near_10
  rw [harg, Real.log_mul (by positivity) hp.ne', Real.log_pow]
  have hc : (anchorLogCenter : ℝ) =
      45*(287209/414355) - ∑ k ∈ Finset.range 12, z^(k+1)/((k : ℝ)+1) := by
    simp [anchorLogCenter, z]
  rw [hc]
  have he : (↑(45 : ℕ) : ℝ)*Real.log 2 + Real.log (1-z) -
      (45*(287209/414355) - ∑ k ∈ Finset.range 12, z^(k+1)/((k : ℝ)+1)) =
      45*(Real.log 2-287209/414355) +
        ((∑ k ∈ Finset.range 12, z^(k+1)/((k : ℝ)+1)) + Real.log (1-z)) := by
    push_cast
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 45 by norm_num)]
  linarith only [htwo, hh]

#print axioms shiftedMoment_drift
#print axioms shiftedMoment_at_rational
#print axioms anchorLogCenter_error

end MertensFullGrid
