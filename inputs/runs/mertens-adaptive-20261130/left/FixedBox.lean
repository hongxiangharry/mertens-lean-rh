import ButheExactPrimitive

/-! Bounds for the aggregate Chebyshev function using a multiplicative moving average. -/

namespace MertensAdaptive.FixedBox

open MeasureTheory Complex ButheExactPrimitive

noncomputable def zeroDifference (a b : ℝ) (z : XiZero) : ℂ :=
  coefficient b z - coefficient a z

theorem integral_le_endpoint {a b : ℝ} (hab : a ≤ b) :
    (∫ t in a..b, Chebyshev.psi t) ≤ (b-a) * Chebyshev.psi b := by
  have hconst : IntervalIntegrable (fun _ : ℝ => Chebyshev.psi b) volume a b :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on hab Chebyshev.psi_mono.intervalIntegrable
    hconst (fun t ht => Chebyshev.psi_mono ht.2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using h

theorem integral_eq_difference {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, Chebyshev.psi t) = psiIntegral b - psiIntegral a := by
  simpa using
    (integrate_psi_by_parts ha hab (W := fun _ => 1) (W' := fun _ => 0)
      continuousOn_const (fun t _ => hasDerivAt_const t 1) intervalIntegrable_const)

/-- An explicitly bounded difference of zero primitives proves a pointwise lower
bound for `ψ`. The inequality uses the average on a continuously moving interval. -/
theorem deficit_of_difference {a b S : ℝ} (ha : 1 ≤ a) (hab : a < b)
    (hS : (∑' z : XiZero, zeroDifference a b z).re ≤ S) :
    b - Chebyshev.psi b ≤ (b-a)/2 + Real.log (2*Real.pi) + (S+2)/(b-a) := by
  have hb := ha.trans hab.le
  have hI := integral_le_endpoint hab.le
  rw [integral_eq_difference (lt_of_lt_of_le zero_lt_one ha) hab.le] at hI
  have hA := (abs_re_le_norm _).trans (primitive_remainder ha)
  have hB := (abs_re_le_norm _).trans (primitive_remainder hb)
  norm_num [← Complex.ofReal_pow, Complex.sub_re, Complex.add_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.div_re] at hA hB
  have he : (∑' z : XiZero, zeroDifference a b z) =
      (∑' z : XiZero, coefficient b z) - (∑' z : XiZero, coefficient a z) :=
    (exact_primitive hb).1.tsum_sub (exact_primitive ha).1
  rw [he, Complex.sub_re] at hS
  have hD : (b-a)*(b-Chebyshev.psi b) ≤ (b-a)^2/2 +
      (b-a) * Real.log (2*Real.pi) + (S+2) := by
    have hbL := (abs_le.mp hB).1
    have haU := (abs_le.mp hA).2
    nlinarith only [hI, hbL, haU, hS]
  have hA := (le_div_iff₀ (sub_pos.mpr hab)).2 (by
    simpa only [mul_comm (b-a) (b-Chebyshev.psi b)] using hD)
  refine hA.trans_eq ?_
  field_simp [ne_of_gt (sub_pos.mpr hab)]

#print axioms integral_le_endpoint
#print axioms integral_eq_difference
#print axioms deficit_of_difference

end MertensAdaptive.FixedBox
