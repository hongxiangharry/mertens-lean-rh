import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import HornerBasics

namespace MertensFullGrid

noncomputable def hornerReal (v : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | terms+1, a => a 0 + hornerReal v terms (fun i => a (i+1)) * v

private theorem div_floor_error {n s : ℕ} (hn : 0 < n) (hs : 0 < s) (a : ℤ) :
    |(a : ℝ) / n / s - ((a / (n : ℤ) : ℤ) : ℝ) / s| ≤ 1 / s := by
  have hni : (0 : ℤ) < n := by exact_mod_cast hn
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hsum : ((a % (n : ℤ) : ℤ) : ℝ) + (n : ℝ) * ((a / (n : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv a n
  have hlo : (0 : ℝ) ≤ ((a % (n : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg a hni.ne'
  have hhi : ((a % (n : ℤ) : ℤ) : ℝ) < (n : ℝ) := by
    exact_mod_cast Int.emod_lt_of_pos a hni
  have hdiff : (a : ℝ) / n / s - ((a / (n : ℤ) : ℤ) : ℝ) / s =
      ((a % (n : ℤ) : ℤ) : ℝ) / n / s := by
    field_simp
    linarith only [hsum]
  rw [hdiff, abs_of_nonneg (div_nonneg (div_nonneg hlo hnr.le) hsr.le)]
  gcongr
  exact (div_le_one hnr).2 hhi.le

/-- Every Horner floor division contributes at most one unit at scale `s`.
The grid coordinate is `v/n` and is held fixed through the recurrence. -/
theorem horner_error {n s : ℕ} (hn : 0 < n) (hs : 0 < s) (v : ℤ)
    (hv : |(v : ℝ) / n| ≤ 1) (terms : ℕ) (a : ℕ → ℤ) :
    |hornerReal ((v : ℝ) / n) terms (fun i => (a i : ℝ) / s) -
      (hornerInt n v terms a : ℝ) / s| ≤ (terms : ℝ) / s := by
  induction terms generalizing a with
  | zero => simp [hornerInt, hornerReal]
  | succ terms ih =>
    let A := hornerReal ((v : ℝ) / n) terms (fun i => (a (i+1) : ℝ) / s)
    let B := hornerInt n v terms (fun i => a (i+1))
    have hstep :
        |(B : ℝ) / s * ((v : ℝ) / n) - ((B * v / (n : ℤ) : ℤ) : ℝ) / s| ≤ 1 / s := by
      have hcast : (B : ℝ) / s * ((v : ℝ) / n) = ((B * v : ℤ) : ℝ) / n / s := by
        rw [Int.cast_mul]
        ring
      rw [hcast]
      exact div_floor_error hn hs _
    have hrec : |(A - (B : ℝ) / s) * ((v : ℝ) / n)| ≤ (terms : ℝ) / s := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans
        (by simpa only [mul_one] using ih (fun i => a (i+1)))
    simp only [hornerReal, hornerInt, Int.cast_add, add_div, Nat.cast_succ]
    change |(a 0 : ℝ) / s + A * ((v : ℝ) / n) -
      ((a 0 : ℝ) / s + ((B * v / (n : ℤ) : ℤ) : ℝ) / s)| ≤ (terms : ℝ) / s + 1 / s
    rw [show (a 0 : ℝ) / s + A * ((v : ℝ) / n) -
        ((a 0 : ℝ) / s + ((B * v / (n : ℤ) : ℤ) : ℝ) / s) =
        (A - (B : ℝ) / s) * ((v : ℝ) / n) +
          ((B : ℝ) / s * ((v : ℝ) / n) - ((B * v / (n : ℤ) : ℤ) : ℝ) / s) by ring]
    exact (abs_add_le _ _).trans (add_le_add hrec hstep)

theorem hornerReal_sum (v : ℝ) (terms : ℕ) (a : ℕ → ℝ) :
    hornerReal v terms a = ∑ i ∈ Finset.range terms, a i * v^i := by
  induction terms generalizing a with
  | zero => simp [hornerReal]
  | succ terms ih =>
    rw [hornerReal, ih, Finset.sum_range_succ', add_comm, Finset.sum_mul]
    simp [pow_succ, mul_assoc]

#print axioms horner_error
#print axioms hornerReal_sum

end MertensFullGrid
