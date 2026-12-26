import TiltedPair

namespace MertensFullGrid.TiltedKernel

open Complex
open scoped BigOperators

/-- For each distinct certified ordinate choose a midpoint and a radius. Any
additional contribution, including excess multiplicity, can be kept in a
separate remainder budget. The real part preserves the sign of each summand. -/
theorem finite_signed_bound {ι : Type*} [Fintype ι] (g center lower radius : ι → ℝ)
    {width u uBound centerBound driftBound : ℝ} (hw : 0 ≤ width)
    (hu : |u| ≤ uBound)
    (hl : ∀ i, 0 < lower i)
    (hg : ∀ i, lower i ≤ g i) (hc : ∀ i, lower i ≤ center i)
    (hr : ∀ i, |g i-center i| ≤ radius i)
    (hcenter : (∑ i, pairedValue width u (center i)).re ≤ centerBound)
    (hdrift : (∑ i, 2*radius i*(2*(uBound+(2/5)*width)/lower i + 1/(lower i)^2)) ≤ driftBound) :
    (∑ i, pairedValue width u (g i)).re ≤ centerBound+driftBound := by
  have hell (i : ι) : 0 ≤ radius i := (abs_nonneg _).trans (hr i)
  have hu₀ : 0 ≤ uBound := (abs_nonneg _).trans hu
  have hel : (∑ i, ‖pairedValue width u (g i)-pairedValue width u (center i)‖) ≤ driftBound := by
    refine (Finset.sum_le_sum fun i _ => ?_).trans hdrift
    have hgi := (hg i).trans (le_abs_self _)
    have hci := (hc i).trans (le_abs_self _)
    refine (pairedValue_drift hw (hl i) hgi hci u).trans ?_
    have hl₀ := (hl i).le
    have hb : 0 ≤ 2*(|u|+(2/5)*width)/lower i + 1/(lower i)^2 := by positivity
    have hd : 2*(|u|+(2/5)*width)/lower i ≤ 2*(uBound+(2/5)*width)/lower i :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add hu le_rfl) (by norm_num : (0:ℝ) ≤ 2)) hl₀
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hr i) (by norm_num : (0:ℝ) ≤ 2))
      (add_le_add hd le_rfl) hb (mul_nonneg (by norm_num) (hell i))
  have hsub := (Complex.re_le_norm _).trans
    ((norm_sum_le _ _).trans hel)
  rw [Finset.sum_sub_distrib, Complex.sub_re] at hsub
  linarith only [hsub, hcenter]

#print axioms finite_signed_bound

end MertensFullGrid.TiltedKernel
