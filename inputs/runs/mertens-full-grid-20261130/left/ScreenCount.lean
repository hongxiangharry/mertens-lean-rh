import ScreenCountConstants
import TiltedShell
import TiltedPair

namespace MertensFullGrid.TiltedKernel

open Complex
open scoped BigOperators

/-- The explicit zero count caps the excess above 2,001,052 distinct
certified ordinates at seven, even when zeros have multiplicities. -/
theorem screen_positive_count :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧
        s.im ≤ Cutoff1240000.screenHeight ∧ riemannZeta s = 0) ∧
      (∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ) ≤ 2001059 := by
  obtain ⟨Z, hZ, hb⟩ := existsCount
    (show 3 ≤ Cutoff1240000.screenHeight by norm_num [Cutoff1240000.screenHeight])
  have hc : countMain Cutoff1240000.screenHeight + countError Cutoff1240000.screenHeight <
      2001060 := by
    exact screen_count_scalar
  have h := (abs_le.mp hb).2
  have hlt : ((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) < 2001060 :=
    (sub_le_iff_le_add.mp h).trans_lt (by linarith only [hc])
  refine ⟨Z, hZ, ?_⟩
  have hn : (∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ) < (2001060 : ℕ) := by exact_mod_cast hlt
  omega

/-- An incomplete spectral list is sufficient once the unrepresented
multiplicity is bounded and confined above a certified positive height. -/
theorem missing_pair_budget {ι : Type*} (s : Finset ι) (g : ι → ℝ)
    (m : ι → ℕ) (u : ℝ) {width H : ℝ}
    (hw : 0 ≤ width) (hH : 0 < H) (hg : ∀ i ∈ s, H ≤ g i)
    (hm : (∑ i ∈ s, m i) ≤ 7) :
    ‖∑ i ∈ s, (m i : ℂ) * pairedValue width u (g i)‖ ≤ 14 / H := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ s, (m i : ℝ) * (2/H) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ((pairedValue_norm hw (hH.trans_le (hg i hi)) u).trans ?_)
        (Nat.cast_nonneg _)
      exact div_le_div_of_nonneg_left (by norm_num) hH (hg i hi)
    _ ≤ 14/H := by
      rw [← Finset.sum_mul, ← Nat.cast_sum]
      have h : ((∑ i ∈ s, m i : ℕ) : ℝ) ≤ 7 := by exact_mod_cast hm
      calc
        _ ≤ 7*(2/H) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring

#print axioms screen_positive_count
#print axioms missing_pair_budget

end MertensFullGrid.TiltedKernel
