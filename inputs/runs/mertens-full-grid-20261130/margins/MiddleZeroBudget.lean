import MiddleBand

namespace MertensFullGrid

open MertensZeroReplay MertensZeroReplay.BracketError MertensFiniteZeroScore
open scoped BigOperators

private theorem sumTriple {α : Type} (a b c : α → ℕ) (rows : List α) (i j k : ℕ) :
    rows.foldl (fun (x,y,z) r => (x+a r,y+b r,z+c r)) (i,j,k) =
      (i+(rows.map a).sum,j+(rows.map b).sum,k+(rows.map c).sum) := by
  induction rows generalizing i j k with
  | nil => simp
  | cons r rows ih => simp [ih, Nat.add_assoc]

/-- Recover the three sums of integer units on the actual bracket list. -/
theorem bracketBudget_components (rows : List Bracket)
    (hb : ∀ r ∈ rows, r.lo < 2^43) :
    bracketBudget (rows.map fun r => r.lo + r.hi*2^43) =
      ((rows.map fun r => massLoUnits r.lo r.hi).sum,
       (rows.map fun r => massHiUnits r.lo r.hi).sum,
       (rows.map fun r => bracketPenaltyUnits r.lo).sum) := by
  let low (n : ℕ) := n % 2^43
  let high (n : ℕ) := n / 2^43
  unfold bracketBudget
  rw [sumTriple]
  simp only [Nat.zero_add, List.map_map]
  have hlo (r : Bracket) (hr : r ∈ rows) : low (r.lo + r.hi*2^43) = r.lo := by
    change (r.lo + r.hi*2^43) % 2^43 = r.lo
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hb r hr)]
  have hhi (r : Bracket) (hr : r ∈ rows) : high (r.lo + r.hi*2^43) = r.hi := by
    change (r.lo + r.hi*2^43) / 2^43 = r.hi
    rw [Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (hb r hr), Nat.zero_add]
  have hl₁ : (rows.map ((fun n => massLoUnits (low n) (high n)) ∘
      fun r => r.lo + r.hi*2^43)) = rows.map (fun r => massLoUnits r.lo r.hi) := by
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
    rw [hlo r hr, hhi r hr]
  have hl₂ : (rows.map ((fun n => massHiUnits (low n) (high n)) ∘
      fun r => r.lo + r.hi*2^43)) = rows.map (fun r => massHiUnits r.lo r.hi) := by
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
    rw [hlo r hr, hhi r hr]
  have hl₃ : (rows.map ((fun n => bracketPenaltyUnits (low n)) ∘
      fun r => r.lo + r.hi*2^43)) = rows.map (fun r => bracketPenaltyUnits r.lo) := by
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp_apply]
    rw [hlo r hr]
  change ((rows.map ((fun n => massLoUnits (low n) (high n)) ∘ _)).sum,
    (rows.map ((fun n => massHiUnits (low n) (high n)) ∘ _)).sum,
    (rows.map ((fun n => bracketPenaltyUnits (low n)) ∘ _)).sum) = _
  rw [hl₁, hl₂, hl₃]

/-- Convert the three checked integer totals and the checked midpoint
transfer into the analytic data required by the middle interval. -/
theorem midpointBounds_of_certificate {rows : List Bracket}
    (C : Certificate rows) (hc : rows.length = 65536)
    (hp : ∀ r ∈ rows, 0 < r.lo)
    (hlo : 12.885005 ≤ (∑ i : Fin rows.length,
      (massLoUnits rows[i].lo rows[i].hi : ℝ)/budgetScale))
    (hhi : (∑ i : Fin rows.length,
      (massHiUnits rows[i].lo rows[i].hi : ℝ)/budgetScale) ≤ 12.885006)
    (hpen : (∑ i : Fin rows.length,
      (bracketPenaltyUnits rows[i].lo : ℝ)/budgetScale) ≤ 0.215273063)
    (hmove : (((rows.map (units · true)).sum : ℕ) : ℝ)/errorScale ≤ 0.186070304) :
    MidpointBounds (fun i : Fin rows.length => BracketError.midpoint rows[i]) C.ordinate where
  count := hc
  mid_pos i := by
    have h₀ : 0 < rows[i].lo := hp _ (List.getElem_mem i.isLt)
    have h₁ : 0 < rows[i].lower := by
      rw [Bracket.lower_eq]
      exact div_pos (by exact_mod_cast h₀) (by norm_num)
    have hm := C.ordinate_mem i
    unfold BracketError.midpoint
    linarith only [h₁, hm.1, hm.2]
  zero_pos := C.ordinate_pos
  zero_inj := C.strictMono.injective
  zero_value := C.zeta_zero
  mass_lo := hlo.trans (Finset.sum_le_sum fun i _ => by
    have h₀ : 0 < rows[i].lo := hp _ (List.getElem_mem i.isLt)
    have h := (midpoint_mass_bound (hi := rows[i].hi) (show 0 < rows[i].lo+rows[i].hi by omega)).1
    have he : BracketError.midpoint rows[i] =
        ((rows[i].lo+rows[i].hi : ℕ) : ℝ)/(2*bracketScale) := by
      rw [BracketError.midpoint, Bracket.lower_eq, Bracket.upper_eq, Nat.cast_add]
      norm_num [bracketScale]
      ring
    rwa [← he] at h)
  mass_hi := (Finset.sum_le_sum fun i _ => by
    have h₀ : 0 < rows[i].lo := hp _ (List.getElem_mem i.isLt)
    have h := (midpoint_mass_bound (hi := rows[i].hi) (show 0 < rows[i].lo+rows[i].hi by omega)).2
    have he : BracketError.midpoint rows[i] =
        ((rows[i].lo+rows[i].hi : ℕ) : ℝ)/(2*bracketScale) := by
      rw [BracketError.midpoint, Bracket.lower_eq, Bracket.upper_eq, Nat.cast_add]
      norm_num [bracketScale]
      ring
    rwa [← he] at h).trans hhi
  penalty := (Finset.sum_le_sum fun i _ => by
    have h₀ : 0 < rows[i].lo := hp _ (List.getElem_mem i.isLt)
    have hi : (rows[i].lo : ℝ)/bracketScale ≤ C.ordinate i := by
      simpa only [Bracket.lower_eq, bracketScale, show (10 : ℕ)^8 = 100000000 by decide, Nat.cast_ofNat] using (C.ordinate_mem i).1.le
    exact bracket_penalty_bound h₀ hi).trans hpen
  midpoint_transfer u hu := (certificate_midpoint_variation C hp hu).trans hmove

#print axioms midpointBounds_of_certificate
#print axioms bracketBudget_components

end MertensFullGrid
