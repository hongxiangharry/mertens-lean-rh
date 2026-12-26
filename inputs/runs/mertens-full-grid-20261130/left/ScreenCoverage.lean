import ScreenCount

namespace MertensFullGrid.TiltedKernel

open Complex
open scoped BigOperators

/-- A set of distinct certified ordinates supplies one copy of each selected
term. Any missing ordinates and excess multiplicities are charged together.
Only below H is exact coverage with multiplicity required. -/
theorem screen_sum_of_selected {ι : Type*} [DecidableEq ι] (Z S : Finset ι)
    (g : ι → ℝ) (m : ι → ℕ) (u : ℝ) {width H : ℝ}
    (hw : 0 ≤ width) (hH : 0 < H) (hSZ : S ⊆ Z)
    (hS : 2001052 ≤ S.card) (hZ : (∑ i ∈ Z, m i) ≤ 2001059)
    (hpos : ∀ i ∈ S, 1 ≤ m i)
    (hlow : ∀ i ∈ Z, g i < H → m i = if i ∈ S then 1 else 0) :
    (∑ i ∈ Z, (m i : ℂ)*pairedValue width u (g i)).re ≤
      (∑ i ∈ S, pairedValue width u (g i)).re + 14/H := by
  let selected (i : ι) : ℕ := if i ∈ S then 1 else 0
  let missing (i : ι) : ℕ := m i - selected i
  let wave (i : ι) := pairedValue width u (g i)
  have hpoint (i : ι) : missing i + selected i = m i := by
    apply Nat.sub_add_cancel
    by_cases hi : i ∈ S
    · simpa [selected, hi] using hpos i hi
    · simp [selected, hi]
  have hcount : (∑ i ∈ Z, selected i) = S.card := by
    simp [selected, Finset.inter_eq_right.mpr hSZ]
  have hm : (∑ i ∈ Z, missing i) ≤ 7 := by
    have ht : (∑ i ∈ Z, (missing i + selected i)) = (∑ i ∈ Z, m i) :=
      Finset.sum_congr rfl (fun i _ => hpoint i)
    rw [Finset.sum_add_distrib, hcount] at ht
    omega
  let high := Z.filter (fun i => H ≤ g i)
  have hr : ∑ i ∈ Z, (missing i : ℂ)*wave i =
      ∑ i ∈ high, (missing i : ℂ)*wave i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases ht : H ≤ g i
    · simp [ht]
    · have hz : missing i = 0 := Nat.sub_eq_zero_of_le (by rw [hlow i hi (lt_of_not_ge ht)])
      simp [ht, hz]
  have hsel : ∑ i ∈ Z, (selected i : ℂ)*wave i = ∑ i ∈ S, wave i := by
    have he : Z.filter (fun i => i ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨And.right, fun hi => ⟨hSZ hi, hi⟩⟩
    rw [← he, Finset.sum_filter]
    simp only [selected, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  have hdecomp : (∑ i ∈ Z, (m i : ℂ)*wave i) =
      (∑ i ∈ high, (missing i : ℂ)*wave i) + ∑ i ∈ S, wave i := by
    rw [← hr, ← hsel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← Nat.cast_add, hpoint]
  have hh : (∑ i ∈ high, missing i) ≤ 7 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; positivity)).trans hm
  have hb := missing_pair_budget high g missing u hw hH
    (fun i hi => (Finset.mem_filter.mp hi).2) hh
  have hb' := (Complex.re_le_norm (∑ i ∈ high, (missing i : ℂ)*wave i)).trans hb
  change (∑ i ∈ Z, (m i : ℂ)*wave i).re ≤ (∑ i ∈ S, wave i).re + 14/H
  rw [hdecomp, Complex.add_re]
  linarith only [hb']

#print axioms screen_sum_of_selected

end MertensFullGrid.TiltedKernel
