import MertensZeroReplay

/-! Moving a selected ordinate anywhere in its certified bracket gives a small
uniform change in the paired sine-proxy score. The arithmetic check rounds the
error to a common denominator before summing separate brackets. -/

namespace MertensZeroReplay

open scoped BigOperators

namespace BracketError

abbrev scale : ℕ := 100000000
abbrev errorScale : ℕ := 10^15

noncomputable def proxy (u γ : ℝ) : ℝ := (1 - Real.sin (γ * u)) / γ

noncomputable def midpoint (r : Bracket) : ℝ := (r.lower + r.upper) / 2

def width (r : Bracket) (centered : Bool) : ℕ :=
  if centered then (r.hi - r.lo + 1) / 2 else r.hi - r.lo

def units (r : Bracket) (centered : Bool) : ℕ :=
  let denominator := r.lo ^ 2
  (errorScale * (66 * r.lo + 4 * scale) * width r centered + denominator - 1) /
    denominator

private theorem ceil_div_mul_ge (n d : ℕ) (hd : 0 < d) :
    n ≤ ((n + d - 1) / d) * d := by
  have h := Nat.mod_add_div (n+d-1) d
  have hr := Nat.mod_lt (n+d-1) hd
  rw [Nat.mul_comm d] at h
  omega

private theorem width_full {r : Bracket} {a b : ℝ}
    (ha : a ∈ Set.Icc r.lower r.upper) (hb : b ∈ Set.Icc r.lower r.upper) :
    |a-b| ≤ ((width r false : ℕ) : ℝ) / scale := by
  have hr : r.lo ≤ r.hi := by
    have hh := ha.1.trans ha.2
    rw [Bracket.lower_eq, Bracket.upper_eq] at hh
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num)).1 hh
  simp only [width, Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hr]
  rw [Bracket.lower_eq, Bracket.upper_eq] at ha hb
  rw [abs_le]
  constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]

private theorem width_midpoint {r : Bracket} {a : ℝ}
    (ha : a ∈ Set.Icc r.lower r.upper) :
    |a - midpoint r| ≤ ((width r true : ℕ) : ℝ) / scale := by
  have hr : r.lo ≤ r.hi := by
    have hh := ha.1.trans ha.2
    rw [Bracket.lower_eq, Bracket.upper_eq] at hh
    exact_mod_cast (div_le_div_iff_of_pos_right (by norm_num)).1 hh
  have h := ceil_div_mul_ge (r.hi-r.lo) 2 (by norm_num)
  have hw : (r.hi : ℝ) - r.lo ≤ ((width r true : ℕ) : ℝ) * 2 := by
    simp only [width, ↓reduceIte]
    norm_cast
  unfold midpoint
  rw [Bracket.lower_eq, Bracket.upper_eq] at ha ⊢
  rw [abs_le]
  constructor <;> linarith only [hw, ha.1, ha.2]

/-- Perturbing both the sine's argument and reciprocal ordinate. -/
theorem score_variation {u a b l : ℝ} (hu : |u| ≤ 33)
    (hl : 0 < l) (ha : l ≤ a) (hb : l ≤ b) :
    |2 * proxy u a - 2 * proxy u b| ≤ (66/l + 4/l^2) * |a-b| := by
  have hap := hl.trans_le ha
  have hbp := hl.trans_le hb
  have hsin := Real.abs_sin_sub_sin_le (b*u) (a*u)
  rw [← sub_mul, abs_mul, abs_sub_comm b a] at hsin
  have hsn := (hsin.trans (mul_le_mul_of_nonneg_left hu (abs_nonneg _)))
  have hone : |1 - Real.sin (b*u)| ≤ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.sin_le_one _))]
    linarith only [Real.neg_one_le_sin (b*u)]
  have heq : proxy u a - proxy u b =
      (Real.sin (b*u) - Real.sin (a*u)) / a +
      (1 - Real.sin (b*u)) * ((b-a)/(a*b)) := by
    unfold proxy
    field_simp
    ring
  have first : |(Real.sin (b*u) - Real.sin (a*u)) / a| ≤ 33/l * |a-b| := by
    rw [abs_div, abs_of_pos hap]
    calc
      _ ≤ (|a-b| * 33)/a := div_le_div_of_nonneg_right hsn hap.le
      _ ≤ (|a-b| * 33)/l := div_le_div_of_nonneg_left (by positivity) hl ha
      _ = _ := by ring
  have second : |(1 - Real.sin (b*u)) * ((b-a)/(a*b))| ≤ 2/l^2 * |a-b| := by
    rw [abs_mul, abs_div, abs_sub_comm b a, abs_of_pos (mul_pos hap hbp)]
    have hden : l^2 ≤ a*b := by rw [pow_two]; exact mul_le_mul ha hb hl.le hap.le
    have hx : |a-b|/(a*b) ≤ |a-b|/l^2 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hden
    calc
      _ ≤ 2 * (|a-b|/l^2) :=
        mul_le_mul hone hx (by positivity) (by norm_num)
      _ = _ := by ring
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), heq]
  calc
    _ ≤ 2 * ((33/l * |a-b|) + (2/l^2 * |a-b|)) :=
      mul_le_mul_of_nonneg_left ((abs_add_le ..).trans (add_le_add first second)) (by norm_num)
    _ = _ := by ring

private theorem rounded {r : Bracket} (hr : 0 < r.lo) (centered : Bool) :
    (66/r.lower + 4/r.lower^2) * (((width r centered : ℕ) : ℝ) / scale) ≤
      ((units r centered : ℕ) : ℝ) / errorScale := by
  have hn := ceil_div_mul_ge (errorScale * (66*r.lo+4*scale) * width r centered)
    (r.lo^2) (by positivity)
  change _ ≤ units r centered * r.lo^2 at hn
  have hd : (0 : ℝ) < r.lo := by exact_mod_cast hr
  have hh : (errorScale : ℝ) * (66*(r.lo : ℝ)+4*scale) * (width r centered : ℝ) ≤
      (units r centered : ℝ) * (r.lo : ℝ)^2 := by exact_mod_cast hn
  rw [Bracket.lower_eq]
  have he : (66/((r.lo : ℝ)/100000000) + 4/((r.lo : ℝ)/100000000)^2) *
      ((width r centered : ℝ)/scale) =
      ((66*(r.lo : ℝ)+4*scale) * (width r centered : ℝ)) / (r.lo : ℝ)^2 := by
    norm_num [scale]
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [hh]

/-- Error for substituting any two ordinates from the same bracket. -/
theorem bracket_variation {r : Bracket} {a b u : ℝ} (hr : 0 < r.lo) (hu : |u| ≤ 33)
    (ha : a ∈ Set.Icc r.lower r.upper) (hb : b ∈ Set.Icc r.lower r.upper) :
    |2 * proxy u a - 2 * proxy u b| ≤ ((units r false : ℕ) : ℝ) / errorScale := by
  have hp : 0 < r.lower := by rw [Bracket.lower_eq]; exact div_pos (by exact_mod_cast hr) (by norm_num)
  exact (score_variation hu hp ha.1 hb.1).trans
    ((mul_le_mul_of_nonneg_left (width_full ha hb) (by positivity)).trans (rounded hr false))

/-- Error for substituting the exact rational midpoint for a root. -/
theorem midpoint_variation {r : Bracket} {a u : ℝ} (hr : 0 < r.lo) (hu : |u| ≤ 33)
    (ha : a ∈ Set.Icc r.lower r.upper) :
    |2 * proxy u a - 2 * proxy u (midpoint r)| ≤ ((units r true : ℕ) : ℝ) / errorScale := by
  have hp : 0 < r.lower := by rw [Bracket.lower_eq]; exact div_pos (by exact_mod_cast hr) (by norm_num)
  have hmp : r.lower ≤ midpoint r := by unfold midpoint; linarith only [ha.1.trans ha.2]
  exact (score_variation hu hp ha.1 hmp).trans
    ((mul_le_mul_of_nonneg_left (width_midpoint ha) (by positivity)).trans (rounded hr true))

/-- A sharded bracket collection admits one deterministic, rational phase-loss budget. -/
theorem certificate_midpoint_variation {rows : List Bracket} (C : Certificate rows)
    (hp : ∀ r ∈ rows, 0 < r.lo) {u : ℝ} (hu : |u| ≤ 33) :
    |(∑ i : Fin rows.length, 2 * proxy u (C.ordinate i)) -
      ∑ i : Fin rows.length, 2 * proxy u (midpoint rows[i])| ≤
      (((rows.map (units · true)).sum : ℕ) : ℝ) / errorScale := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ i : Fin rows.length, ((units rows[i] true : ℕ) : ℝ) / errorScale := by
      apply Finset.sum_le_sum
      intro i _
      have h := C.ordinate_mem i
      exact midpoint_variation (hp _ (List.getElem_mem i.isLt)) hu ⟨h.1.le, h.2.le⟩
    _ = _ := by
      have hmap : List.ofFn (fun i : Fin rows.length => units rows[i.val] true) =
          rows.map (fun r => units r true) := List.ofFn_getElem_eq_map rows (fun r => units r true)
      simp only [← Finset.sum_div, ← Nat.cast_sum, ← List.sum_ofFn, Fin.getElem_fin, hmap]

#print axioms score_variation
#print axioms bracket_variation
#print axioms midpoint_variation
#print axioms certificate_midpoint_variation

end BracketError
end MertensZeroReplay
