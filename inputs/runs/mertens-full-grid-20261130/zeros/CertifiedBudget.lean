import MiddleBand

namespace MertensFullGrid

open MertensZeroReplay MertensZeroReplay.BracketError MertensAdaptive
open MertensFiniteZeroScore MertensKernel.Phase
open scoped BigOperators

def packedBracket (r : Bracket) : ℕ := r.lo + r.hi * 2^43

/-- Midpoint numerators in the order of the certified zero list. -/
def midpointCodes (rows : List Bracket) : List ℕ :=
  rows.map (fun r => r.lo + r.hi)

@[simp] theorem midpointCodes_length (rows : List Bracket) :
    (midpointCodes rows).length = rows.length := by
  simp [midpointCodes]

theorem midpointCodes_append (left right : List Bracket) :
    midpointCodes (left ++ right) = midpointCodes left ++ midpointCodes right :=
  List.map_append

theorem midpoint_eq_code {rows : List Bracket} (i : Fin rows.length) :
    midpoint rows[i] = ((midpointCodes rows)[i.val]'(by simp) : ℝ) /
      (2 * bracketScale) := by
  simp only [midpointCodes, List.getElem_map, BracketError.midpoint, Bracket.lower_eq, Bracket.upper_eq,
    Nat.cast_add, bracketScale, Fin.getElem_fin]
  ring

private def bracketUnitsStep (acc : ℕ × ℕ × ℕ) (r : Bracket) : ℕ × ℕ × ℕ :=
  (acc.1 + massLoUnits r.lo r.hi, acc.2.1 + massHiUnits r.lo r.hi,
   acc.2.2 + bracketPenaltyUnits r.lo)

private theorem bracketUnits_fold (rows : List Bracket) (acc : ℕ × ℕ × ℕ) :
    rows.foldl bracketUnitsStep acc =
      (acc.1 + (rows.map (fun r => massLoUnits r.lo r.hi)).sum,
       acc.2.1 + (rows.map (fun r => massHiUnits r.lo r.hi)).sum,
       acc.2.2 + (rows.map (fun r => bracketPenaltyUnits r.lo)).sum) := by
  induction rows generalizing acc with
  | nil => simp
  | cons r rows ih =>
    simp only [List.foldl_cons, ih, bracketUnitsStep, List.map_cons, List.sum_cons,
      Nat.add_assoc]

private theorem packed_fold (rows : List Bracket) (acc : ℕ × ℕ × ℕ)
    (hb : ∀ r ∈ rows, r.lo < 2^43) :
    (rows.map packedBracket).foldl (fun (massLo, massHi, penalty) row =>
      let lo := row % 2^43
      let hi := row / 2^43
      (massLo + massLoUnits lo hi, massHi + massHiUnits lo hi,
       penalty + bracketPenaltyUnits lo)) acc = rows.foldl bracketUnitsStep acc := by
  induction rows generalizing acc with
  | nil => rfl
  | cons r rows ih =>
    rcases acc with ⟨a, b, p⟩
    have hlt := hb r (by simp)
    have hmod : packedBracket r % 2^43 = r.lo := by
      rw [packedBracket, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    have hdiv : packedBracket r / 2^43 = r.hi := by
      rw [packedBracket, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hlt, zero_add]
    simp only [List.map_cons, List.foldl_cons, hmod, hdiv, bracketUnitsStep]
    exact ih _ (fun x hx => hb x (by simp [hx]))

theorem bracketBudget_eq_sums {rows : List Bracket} (hb : ∀ r ∈ rows, r.lo < 2^43) :
    bracketBudget (rows.map packedBracket) =
      ((rows.map (fun r => massLoUnits r.lo r.hi)).sum,
       (rows.map (fun r => massHiUnits r.lo r.hi)).sum,
       (rows.map (fun r => bracketPenaltyUnits r.lo)).sum) := by
  rw [bracketBudget, packed_fold rows _ hb, bracketUnits_fold]
  simp

theorem bracketBudget_append {left right : List Bracket}
    (hl : ∀ r ∈ left, r.lo < 2^43) (hr : ∀ r ∈ right, r.lo < 2^43) :
    bracketBudget ((left ++ right).map packedBracket) =
      let l := bracketBudget (left.map packedBracket)
      let r := bracketBudget (right.map packedBracket)
      (l.1 + r.1, l.2.1 + r.2.1, l.2.2 + r.2.2) := by
  have hall : ∀ r ∈ left ++ right, r.lo < 2^43 := by
    intro r hm
    exact (List.mem_append.mp hm).elim (hl r) (hr r)
  rw [bracketBudget_eq_sums hall, bracketBudget_eq_sums hl, bracketBudget_eq_sums hr]
  simp only [List.map_append, List.sum_append]

/-- A single checked endpoint bounds the packing field throughout the list. -/
theorem bracket_lo_lt_of_last {rows : List Bracket} (C : Certificate rows)
    {last : Bracket} {cap : ℕ} (h : rows.getLast? = some last) (hlt : last.lo < cap) :
    ∀ r ∈ rows, r.lo < cap := by
  obtain ⟨before, hrows⟩ := List.getLast?_eq_some_iff.mp h
  intro r hm
  rw [hrows, List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | rfl
  · have hpair := C.disjoint
    rw [hrows, List.pairwise_append] at hpair
    have hrl : r.hi ≤ last.lo := hpair.2.2 r hm last (by simp)
    obtain ⟨γ, hγ, _⟩ := C.contains r (by rw [hrows]; exact List.mem_append_left _ hm)
    have hwidth := hγ.1.trans hγ.2
    rw [Bracket.lower_eq, Bracket.upper_eq] at hwidth
    have hrh : r.lo < r.hi := by
      exact_mod_cast (div_lt_div_iff_of_pos_right (by norm_num : 0 < (100000000 : ℝ))).mp hwidth
    exact hrh.trans_le hrl |>.trans hlt
  · exact hlt

private theorem sum_scaled {rows : List Bracket} (f : Bracket → ℕ) :
    (∑ i : Fin rows.length, (f rows[i] : ℝ) / budgetScale) =
      (((rows.map f).sum : ℕ) : ℝ) / budgetScale := by
  have hmap : List.ofFn (fun i : Fin rows.length => f rows[i.val]) = rows.map f :=
    List.ofFn_getElem_eq_map rows f
  simp only [← Finset.sum_div, ← Nat.cast_sum, ← List.sum_ofFn, Fin.getElem_fin, hmap]

/-- Soundness of the finite integer budget for the selected zero brackets. -/
theorem certifiedBracketBudgets {rows : List Bracket} (C : Certificate rows)
    (hp : ∀ r ∈ rows, 0 < r.lo) (hb : ∀ r ∈ rows, r.lo < 2^43)
    {mlo mhi pen : ℕ} (hbudget : bracketBudget (rows.map packedBracket) = (mlo, mhi, pen)) :
    (mlo : ℝ) / budgetScale ≤ ∑ i : Fin rows.length, 2 / midpoint rows[i] ∧
    (∑ i : Fin rows.length, 2 / midpoint rows[i]) ≤ (mhi : ℝ) / budgetScale ∧
    (∑ i : Fin rows.length, 2 * proxyError 1550001 (C.ordinate i)) ≤ (pen : ℝ) / budgetScale := by
  have hm (i : Fin rows.length) :
      2 / (((rows[i].lo + rows[i].hi : ℕ) : ℝ) / (2 * bracketScale)) = 2 / midpoint rows[i] := by
    rw [midpoint_eq_code]
    simp [midpointCodes]
  have hlo (i : Fin rows.length) : 0 < rows[i].lo := hp _ (List.getElem_mem i.isLt)
  have bounds (i : Fin rows.length) :=
    midpoint_mass_bound (lo := rows[i].lo) (hi := rows[i].hi) (Nat.add_pos_left (hlo i) _)
  have lo := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin rows.length))) (fun i _ => (bounds i).1)
  have hi := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin rows.length))) (fun i _ => (bounds i).2)
  have root_lo (i : Fin rows.length) : (rows[i].lo : ℝ) / bracketScale ≤ C.ordinate i := by
    change (rows[i].lo : ℝ) / 100000000 ≤ C.ordinate i
    simpa only [Bracket.lower_eq] using (C.ordinate_mem i).1.le
  have penalty := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin rows.length)))
    (fun i _ => bracket_penalty_bound (hlo i) (root_lo i))
  rw [bracketBudget_eq_sums hb] at hbudget
  obtain ⟨fl, fh, fp⟩ := Prod.mk.inj hbudget |>.imp_right Prod.mk.inj
  simp_rw [hm] at lo hi
  rw [sum_scaled (fun r => massLoUnits r.lo r.hi), fl] at lo
  rw [sum_scaled (fun r => massHiUnits r.lo r.hi), fh] at hi
  rw [sum_scaled (fun r => bracketPenaltyUnits r.lo), fp] at penalty
  exact ⟨lo, hi, penalty⟩

/-- Assemble the midpoint side of the full middle-band theorem. -/
theorem midpointBounds_of_certificate {rows : List Bracket} (C : Certificate rows)
    (hcount : rows.length = 65536)
    (hp : ∀ r ∈ rows, 0 < r.lo) (hb : ∀ r ∈ rows, r.lo < 2^43)
    {mlo mhi pen : ℕ} (hbudget : bracketBudget (rows.map packedBracket) = (mlo, mhi, pen))
    (hl : 12885005000000000 ≤ mlo) (hh : mhi ≤ 12885006000000000)
    (hpen : pen ≤ 215273063000000)
    (htransfer : (rows.map (units · true)).sum ≤ 186070304000000) :
    MidpointBounds (fun i : Fin rows.length => midpoint rows[i]) C.ordinate := by
  obtain ⟨lo, hi, penalty⟩ := certifiedBracketBudgets C hp hb hbudget
  refine ⟨hcount, ?_, C.ordinate_pos, C.strictMono.injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hlower : (0 : ℝ) < rows[i].lo := by exact_mod_cast hp _ (List.getElem_mem i.isLt)
    unfold BracketError.midpoint
    rw [Bracket.lower_eq, Bracket.upper_eq]
    positivity
  · exact C.zeta_zero
  · have h : (12885005000000000 : ℝ) ≤ mlo := by exact_mod_cast hl
    refine le_trans ?_ lo
    norm_num [budgetScale]
    linarith only [h]
  · have h : (mhi : ℝ) ≤ 12885006000000000 := by exact_mod_cast hh
    refine hi.trans ?_
    norm_num [budgetScale]
    linarith only [h]
  · have h : (pen : ℝ) ≤ 215273063000000 := by exact_mod_cast hpen
    refine penalty.trans ?_
    norm_num [budgetScale]
    linarith only [h]
  · intro u hu
    have move := certificate_midpoint_variation C hp hu
    have h : (((rows.map (units · true)).sum : ℕ) : ℝ) ≤ 186070304000000 := by
      exact_mod_cast htransfer
    refine move.trans ((div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ errorScale)).trans_eq ?_)
    norm_num [errorScale]

#print axioms midpoint_eq_code
#print axioms bracketBudget_eq_sums
#print axioms bracketBudget_append
#print axioms bracket_lo_lt_of_last
#print axioms certifiedBracketBudgets
#print axioms midpointBounds_of_certificate

end MertensFullGrid
