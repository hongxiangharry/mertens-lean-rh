import Mathlib

/-! The compact quadratic log weight used in the alternative tail model. -/

namespace MertensAdaptive.BetaKernel

open Complex MeasureTheory

noncomputable def primitive (a : ℂ) (v : ℝ) : ℂ :=
  -(6 * Complex.exp (-a * v) *
      (((v : ℂ) * (1-v))*a^2 + (1-2*(v : ℂ))*a - 2))/a^3

private theorem hasDerivAt_primitive (a : ℂ) (ha : a ≠ 0) (v : ℝ) :
    HasDerivAt (primitive a) (6*(v : ℂ)*(1-v)*Complex.exp (-a*v)) v := by
  have hv := (hasDerivAt_id' v).ofReal_comp
  have hA := (hv.mul ((hasDerivAt_const v (1 : ℂ)).sub hv)).mul_const (a^2)
  have hB := ((hasDerivAt_const v (1 : ℂ)).sub (hv.const_mul (2 : ℂ))).mul_const a
  have hQ := (hA.add hB).sub_const 2
  have hE := (hv.const_mul (-a)).cexp.const_mul (6 : ℂ)
  convert ((hE.mul hQ).neg).div_const (a^3) using 1
  · funext t
    rfl
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Complex.ofReal_one]
    field_simp
    ring

theorem transform (a : ℂ) (ha : a ≠ 0) :
    (∫ v : ℝ in (0 : ℝ)..1, 6*(v : ℂ)*(1-v)*Complex.exp (-a*v)) =
      6*((a-2)+(a+2)*Complex.exp (-a))/a^3 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_primitive a ha v)
    ((by fun_prop : Continuous (fun v : ℝ => 6*(v : ℂ)*(1-v)*Complex.exp (-a*v))).intervalIntegrable _ _)]
  simp [primitive]
  ring

/-- The transform loses two powers of the complex frequency even at the right endpoint. -/
theorem transform_tail (a : ℂ) (ha : a ≠ 0) (hap : 0 ≤ a.re) :
    ‖∫ v : ℝ in (0 : ℝ)..1, 6*(v : ℂ)*(1-v)*Complex.exp (-a*v)‖ ≤
      12/‖a‖^2 + 24/‖a‖^3 := by
  rw [transform a ha]
  have he : ‖Complex.exp (-a)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hap)
  have hminus : ‖a - (2 : ℂ)‖ ≤ ‖a‖ + 2 := by
    simpa using norm_sub_le a (2 : ℂ)
  have hplus : ‖a + (2 : ℂ)‖ ≤ ‖a‖ + 2 := by
    simpa using norm_add_le a (2 : ℂ)
  have hterm : ‖(a-2)+(a+2)*Complex.exp (-a)‖ ≤ 2*‖a‖ + 4 := by
    calc
      _ ≤ ‖a-(2 : ℂ)‖ + ‖(a+2)*Complex.exp (-a)‖ := norm_add_le _ _
      _ ≤ (‖a‖+2)+(‖a‖+2)*1 := by
        rw [norm_mul]
        gcongr
      _ = _ := by ring
  have hn := norm_ne_zero_iff.mpr ha
  calc
    _ = 6*‖(a-2)+(a+2)*Complex.exp (-a)‖/‖a‖^3 := by norm_num [norm_mul, norm_div]
    _ ≤ 6*(2*‖a‖+4)/‖a‖^3 := by gcongr
    _ = _ := by field_simp [hn]; ring

#print axioms transform
#print axioms transform_tail

end MertensAdaptive.BetaKernel
