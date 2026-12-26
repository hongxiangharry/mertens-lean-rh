module
public import LeftMCTotal
@[expose] public section

namespace MertensFullGrid.LeftCoeff

open Complex MertensFullGrid.TiltedKernel
open scoped BigOperators

set_option maxHeartbeats 4000000

theorem leftMC_entries_length : LeftMCTotal.entries.length = 2001052 :=
  LeftMCTotal.entries_length

noncomputable def leftGamma (i : Fin LeftMCTotal.entries.length) : ℝ :=
  ((LeftMCTotal.entries[i].1 : ℕ) : ℝ) / (denominator : ℝ)

noncomputable def leftAmp (i : Fin LeftMCTotal.entries.length) : ℂ :=
  amplitudePolynomial 0.00000486 (leftGamma i) 40

private theorem entry_amp_eq (i : Fin LeftMCTotal.entries.length) :
    ampPoly LeftMCTotal.entries[i].1 = LeftMCTotal.entries[i].2 := by
  have h := List.all_eq_true.mp LeftMCTotal.amp_checked LeftMCTotal.entries[i] (List.getElem_mem i.isLt)
  rw [← ampPolyFast_eq]
  simpa only [beq_iff_eq] using h

private theorem entry_guard_ok (i : Fin LeftMCTotal.entries.length) :
    normUpperGuard LeftMCTotal.entries[i].1 LeftMCTotal.entries[i].2
      (LeftMCTotal.rs[i.val]'(by rw [LeftMCTotal.len_eq]; exact i.isLt)) = true := by
  have hzip_len : (List.zip LeftMCTotal.entries LeftMCTotal.rs).length = LeftMCTotal.entries.length := by
    rw [List.length_zip, LeftMCTotal.len_eq, Nat.min_self]
  have hi : i.val < (List.zip LeftMCTotal.entries LeftMCTotal.rs).length := by omega
  have hmem := List.getElem_mem hi
  have hall := List.all_eq_true.mp LeftMCTotal.guard_ok _ hmem
  rw [List.getElem_zip] at hall
  exact hall

theorem all_leftAmp_norm_le_quarter (i : Fin LeftMCTotal.entries.length) :
    ‖leftAmp i‖ ≤ 1 / 4 :=
  amp_norm_le_quarter_of_guard (entry_guard_ok i) (entry_amp_eq i)

theorem total_leftAmp_mass_le :
    (∑ i : Fin LeftMCTotal.entries.length, ‖leftAmp i‖) ≤ 22.3 := by
  have hterm : ∀ i : Fin LeftMCTotal.entries.length,
      ‖leftAmp i‖ ≤ ((LeftMCTotal.rs[i.val]'(by rw [LeftMCTotal.len_eq]; exact i.isLt) : ℕ) : ℝ) / (scale : ℝ) + 5 / 10 ^ 11 :=
    fun i => amp_norm_le_of_guard (entry_guard_ok i) (entry_amp_eq i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, ← Nat.cast_sum] at hsum
  have hrs : (∑ i : Fin LeftMCTotal.entries.length, LeftMCTotal.rs[i.val]'(by rw [LeftMCTotal.len_eq]; exact i.isLt)) =
      LeftMCTotal.rs.sum := by
    have hofFn : List.ofFn (fun i : Fin LeftMCTotal.entries.length => LeftMCTotal.rs[i.val]'(by rw [LeftMCTotal.len_eq]; exact i.isLt)) =
        LeftMCTotal.rs := by
      apply List.ext_getElem
      · simp [LeftMCTotal.len_eq]
      · intro k hk1 hk2
        simp
    rw [← List.sum_ofFn, hofFn]
  have hlenR : (LeftMCTotal.entries.length : ℝ) = 2001052 := by exact_mod_cast leftMC_entries_length
  rw [hrs, LeftMCTotal.mass_eq, hlenR] at hsum
  refine hsum.trans ?_
  norm_num [scale]

theorem total_leftAmp_curv_le :
    (∑ i : Fin LeftMCTotal.entries.length, (leftGamma i) ^ 2 * ‖leftAmp i‖) ≤ 1.75e12 := by
  have hterm : ∀ i : Fin LeftMCTotal.entries.length,
      (leftGamma i) ^ 2 * ‖leftAmp i‖ ≤
        ((curvTerm LeftMCTotal.entries[i].1 (LeftMCTotal.rs[i.val]'(by rw [LeftMCTotal.len_eq]; exact i.isLt)) : ℕ) : ℝ) / (scale : ℝ) +
          (1200000 : ℝ) ^ 2 * (5 / 10 ^ 11) :=
    fun i => amp_curv_le_of_guard (entry_guard_ok i) (entry_amp_eq i)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, ← Nat.cast_sum] at hsum
  have hcurv : (∑ i : Fin LeftMCTotal.entries.length,
        curvTerm LeftMCTotal.entries[i].1 (LeftMCTotal.rs[i.val]'(by rw [LeftMCTotal.len_eq]; exact i.isLt))) =
      ((List.zip LeftMCTotal.entries LeftMCTotal.rs).map (fun ((g, _), r) => curvTerm g r)).sum := by
    have hofFn : List.ofFn (fun i : Fin LeftMCTotal.entries.length =>
          curvTerm LeftMCTotal.entries[i].1 (LeftMCTotal.rs[i.val]'(by rw [LeftMCTotal.len_eq]; exact i.isLt))) =
        (List.zip LeftMCTotal.entries LeftMCTotal.rs).map (fun ((g, _), r) => curvTerm g r) := by
      apply List.ext_getElem
      · simp [List.length_zip, LeftMCTotal.len_eq]
      · intro k hk1 hk2
        simp [List.getElem_zip]
    rw [← List.sum_ofFn, hofFn]
  have hlenR : (LeftMCTotal.entries.length : ℝ) = 2001052 := by exact_mod_cast leftMC_entries_length
  rw [hcurv, LeftMCTotal.curv_eq, hlenR] at hsum
  refine hsum.trans ?_
  norm_num [scale]

#print axioms leftMC_entries_length
#print axioms all_leftAmp_norm_le_quarter
#print axioms total_leftAmp_mass_le
#print axioms total_leftAmp_curv_le

end MertensFullGrid.LeftCoeff
