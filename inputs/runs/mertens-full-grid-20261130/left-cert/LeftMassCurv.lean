module
public import LeftCoeffProof
@[expose] public section

namespace MertensFullGrid.LeftCoeff

open Complex MertensAdaptive MertensFullGrid.TiltedKernel
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- Check that `r` upper-bounds `‖value amp‖ * scale`, `amp` is within `1/4`, and `gCode` is in `[10, 1200000]`. -/
def normUpperGuard (gCode : Nat) (amp : Pair) (r : Nat) : Bool :=
  decide (10 * denominator ≤ gCode ∧ gCode ≤ 1200000 * denominator ∧
    amp.1 * amp.1 + amp.2 * amp.2 ≤ (r : Int) * (r : Int) ∧
    r ≤ 2 ^ 58 - 10 ^ 10)

/-- Integer curvature term `⌈(gCode / 2e8)^2 * r⌉` in units of `scale`. -/
def curvTerm (gCode r : Nat) : Nat :=
  (gCode * gCode * r) / (denominator * denominator) + 1

theorem norm_value_le_of_sq {amp : Pair} {r : Nat}
    (h : amp.1 * amp.1 + amp.2 * amp.2 ≤ (r : Int) * (r : Int)) :
    ‖value amp‖ ≤ (r : ℝ) / (scale : ℝ) := by
  have hsp : (0 : ℝ) < scale := by norm_num [scale]
  have hsq : ‖value amp‖ ^ 2 ≤ ((r : ℝ) / (scale : ℝ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [value, Fixed.value, ← sq, div_pow, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hr : (amp.1 : ℝ) * (amp.1 : ℝ) + (amp.2 : ℝ) * (amp.2 : ℝ) ≤ (r : ℝ) * (r : ℝ) := by
      exact_mod_cast h
    nlinarith only [hr]
  exact le_of_sq_le_sq hsq (by positivity)

theorem amp_norm_le_of_guard {gCode : Nat} {amp : Pair} {r : Nat}
    (hg : normUpperGuard gCode amp r = true)
    (hamp : ampPoly gCode = amp) :
    ‖amplitudePolynomial 0.00000486 ((gCode : ℝ) / (denominator : ℝ)) 40‖ ≤
      (r : ℝ) / (scale : ℝ) + 5 / 10 ^ 11 := by
  simp only [normUpperGuard, decide_eq_true_eq] at hg
  obtain ⟨hlo, hhi, hsq, _⟩ := hg
  have herr := ampPoly_error (gCode := gCode) hlo hhi
  rw [hamp] at herr
  have hv := norm_value_le_of_sq hsq
  have htri := norm_add_le (amplitudePolynomial 0.00000486 ((gCode : ℝ) / (denominator : ℝ)) 40 - value amp) (value amp)
  rw [sub_add_cancel, norm_sub_rev] at htri
  linarith only [htri, herr, hv]

theorem amp_norm_le_quarter_of_guard {gCode : Nat} {amp : Pair} {r : Nat}
    (hg : normUpperGuard gCode amp r = true)
    (hamp : ampPoly gCode = amp) :
    ‖amplitudePolynomial 0.00000486 ((gCode : ℝ) / (denominator : ℝ)) 40‖ ≤ 1 / 4 := by
  have h1 := amp_norm_le_of_guard hg hamp
  simp only [normUpperGuard, decide_eq_true_eq] at hg
  have hr : r ≤ 288230366151711744 := by
    have := hg.2.2.2
    omega
  have hrR : (r : ℝ) ≤ 288230366151711744 := by exact_mod_cast hr
  have hdiv : (r : ℝ) / (scale : ℝ) + 5 / 10 ^ 11 ≤ 1 / 4 := by
    norm_num [scale]
    linarith only [hrR]
  linarith only [h1, hdiv]

theorem amp_curv_le_of_guard {gCode : Nat} {amp : Pair} {r : Nat}
    (hg : normUpperGuard gCode amp r = true)
    (hamp : ampPoly gCode = amp) :
    ((gCode : ℝ) / (denominator : ℝ)) ^ 2 *
      ‖amplitudePolynomial 0.00000486 ((gCode : ℝ) / (denominator : ℝ)) 40‖ ≤
      (curvTerm gCode r : ℝ) / (scale : ℝ) + (1200000 : ℝ) ^ 2 * (5 / 10 ^ 11) := by
  have h1 := amp_norm_le_of_guard hg hamp
  simp only [normUpperGuard, decide_eq_true_eq] at hg
  have hg_le : (gCode : ℝ) / (denominator : ℝ) ≤ 1200000 := by
    have : (gCode : ℝ) ≤ 1200000 * (denominator : ℝ) := by exact_mod_cast hg.2.1
    rw [div_le_iff₀ (by norm_num [denominator])]
    exact this
  have hg_sq : ((gCode : ℝ) / (denominator : ℝ)) ^ 2 ≤ (1200000 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hg_le 2
  have hmul : ((gCode : ℝ) / (denominator : ℝ)) ^ 2 *
      ‖amplitudePolynomial 0.00000486 ((gCode : ℝ) / (denominator : ℝ)) 40‖ ≤
      ((gCode : ℝ) / (denominator : ℝ)) ^ 2 * ((r : ℝ) / (scale : ℝ)) +
      ((gCode : ℝ) / (denominator : ℝ)) ^ 2 * (5 / 10 ^ 11) := by
    have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ((gCode : ℝ) / (denominator : ℝ)) ^ 2)
    linarith only [h]
  have hcurv : ((gCode : ℝ) / (denominator : ℝ)) ^ 2 * ((r : ℝ) / (scale : ℝ)) ≤
      (curvTerm gCode r : ℝ) / (scale : ℝ) := by
    have hsp : (0 : ℝ) < scale := by norm_num [scale]
    have hdp : (0 : ℝ) < (denominator * denominator : ℕ) := by norm_num [denominator]
    have hlt : gCode * gCode * r < curvTerm gCode r * (denominator * denominator) := by
      unfold curvTerm
      have hpos : 0 < denominator * denominator := by decide
      have hdm := Nat.div_add_mod (gCode * gCode * r) (denominator * denominator)
      have hmod := Nat.mod_lt (gCode * gCode * r) hpos
      nlinarith only [hdm, hmod]
    have hltR : ((gCode * gCode * r : ℕ) : ℝ) ≤
        (curvTerm gCode r : ℝ) * ((denominator * denominator : ℕ) : ℝ) := by
      exact_mod_cast hlt.le
    have hdiv : ((gCode : ℝ) / (denominator : ℝ)) ^ 2 * (r : ℝ) ≤ (curvTerm gCode r : ℝ) := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < (denominator : ℝ) ^ 2)]
      push_cast at hltR
      norm_num [denominator] at hltR ⊢
      nlinarith only [hltR]
    calc
      ((gCode : ℝ) / (denominator : ℝ)) ^ 2 * ((r : ℝ) / (scale : ℝ))
          = (((gCode : ℝ) / (denominator : ℝ)) ^ 2 * (r : ℝ)) / (scale : ℝ) := by ring
      _ ≤ (curvTerm gCode r : ℝ) / (scale : ℝ) := div_le_div_of_nonneg_right hdiv hsp.le
  have htail : ((gCode : ℝ) / (denominator : ℝ)) ^ 2 * (5 / 10 ^ 11) ≤
      (1200000 : ℝ) ^ 2 * (5 / 10 ^ 11) :=
    mul_le_mul_of_nonneg_right hg_sq (by positivity)
  linarith only [hmul, hcurv, htail]

#print axioms amp_norm_le_of_guard
#print axioms amp_norm_le_quarter_of_guard
#print axioms amp_curv_le_of_guard

end MertensFullGrid.LeftCoeff
