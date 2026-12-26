import BracketBudgetBasics
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MertensFullGrid

private theorem le_ceil_mul (a b : ℕ) (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  have h := Nat.mod_add_div (a+b-1) b
  have r := Nat.mod_lt (a+b-1) hb
  rw [Nat.mul_comm b] at h
  unfold ceilDiv
  omega

private theorem floor_bound {a b : ℕ} (hb : 0 < b) :
    ((a/b : ℕ) : ℝ)/budgetScale ≤ (a : ℝ)/b/budgetScale := by
  have h : ((a/b : ℕ) : ℝ)*(b : ℝ) ≤ a := by
    exact_mod_cast Nat.div_mul_le_self a b
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_right ((le_div_iff₀ hbr).2 h) (by positivity)

private theorem ceil_bound {a b : ℕ} (hb : 0 < b) :
    (a : ℝ)/b/budgetScale ≤ (ceilDiv a b : ℝ)/budgetScale := by
  have h : (a : ℝ) ≤ (ceilDiv a b : ℝ)*(b : ℝ) := by
    exact_mod_cast le_ceil_mul a b hb
  have hbr : (0:ℝ) < b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_right ((div_le_iff₀ hbr).2 h) (by positivity)

/-- The row's common-denominator integers round the midpoint mass outward. -/
theorem midpoint_mass_bound {lo hi : ℕ} (hp : 0 < lo+hi) :
    ((massLoUnits lo hi : ℕ) : ℝ)/budgetScale ≤ 2/(((lo+hi : ℕ) : ℝ)/(2*bracketScale)) ∧
      2/(((lo+hi : ℕ) : ℝ)/(2*bracketScale)) ≤ ((massHiUnits lo hi : ℕ) : ℝ)/budgetScale := by
  have he : 2/(((lo+hi : ℕ) : ℝ)/(2*bracketScale)) =
      ((4*bracketScale*budgetScale : ℕ) : ℝ)/(lo+hi : ℕ)/budgetScale := by
    have hx : (0:ℝ) < (lo:ℝ)+hi := by exact_mod_cast hp
    norm_num [bracketScale, budgetScale, Nat.cast_add]
    field_simp [hx.ne']
    norm_num
  rw [he]
  exact ⟨floor_bound hp, ceil_bound hp⟩

/-- For any positive zero meeting the lower endpoint of the selected bracket,
the integer witness bounds the paired proxy error. -/
theorem bracket_penalty_bound {lo : ℕ} {g : ℝ} (hp : 0 < lo) (hg : (lo : ℝ)/bracketScale ≤ g) :
    2*(1/g^2+2/1550001) ≤ ((bracketPenaltyUnits lo : ℕ) : ℝ)/budgetScale := by
  have hplo : 0 < (lo : ℝ)/bracketScale := div_pos (by exact_mod_cast hp) (by positivity)
  have hpow := pow_le_pow_left₀ hplo.le hg 2
  have hrec := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) (by positivity) hpow
  have hp2 : 0 < lo^2 := by positivity
  have hfirst := ceil_bound (a := 2*bracketScale^2*budgetScale) hp2
  have hsecond := ceil_bound (a := 4*budgetScale) (show 0 < 1550001 by decide)
  have he₁ : (2:ℝ)/((lo : ℝ)/bracketScale)^2 =
      ((2*bracketScale^2*budgetScale : ℕ) : ℝ)/(lo^2 : ℕ)/budgetScale := by
    norm_num [bracketScale, budgetScale, Nat.cast_pow]
    ring
  have he₂ : (4:ℝ)/1550001 = ((4*budgetScale : ℕ) : ℝ)/1550001/budgetScale := by
    norm_num [budgetScale]
  rw [← he₁] at hfirst
  have hsecond' : (4 : ℝ)/1550001 ≤ (ceilDiv (4*budgetScale) 1550001 : ℝ)/budgetScale := by
    rw [he₂]
    exact hsecond
  have hh := add_le_add hfirst hsecond'
  unfold bracketPenaltyUnits
  rw [Nat.cast_add, add_div]
  calc
    _ ≤ 2*(1/((lo : ℝ)/bracketScale)^2+2/1550001) :=
      mul_le_mul_of_nonneg_left (add_le_add hrec le_rfl) (by norm_num)
    _ = 2/((lo : ℝ)/bracketScale)^2+4/1550001 := by ring
    _ ≤ _ := hh

/-- The tighter penalty bound leaves room for all midpoint-grid losses. The
remaining transform hypothesis combines moment input and FFT errors. -/
theorem midpoint_total_loss {mass penalty move transform : ℝ}
    (hm : mass ≤ 12.885006) (hp : penalty ≤ 0.215273063)
    (hg : move ≤ 0.116070304) (hf : transform ≤ 0.0000014) :
    penalty + move + 1/2 + mass*((1571:ℝ)/2000)^7*(8/(7*5040)) + transform + 7/(2:ℝ)^60 ≤
      0.831884 := by
  have ht : mass*((1571:ℝ)/2000)^7*(8/(7*5040)) ≤ 0.000539101 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
      (by positivity)).trans ?_
    norm_num
  have hh : (7/(2:ℝ)^60) ≤ 1/10^17 := by norm_num
  linarith only [hp, hg, hf, ht, hh]

#print axioms midpoint_mass_bound
#print axioms bracket_penalty_bound
#print axioms midpoint_total_loss

end MertensFullGrid
