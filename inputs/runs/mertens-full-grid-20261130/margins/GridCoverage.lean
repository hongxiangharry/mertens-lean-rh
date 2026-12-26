import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace MertensFullGrid

open Real

private theorem exp_end_lower : (104000005600000 : ℝ) <
    40000000000000 * exp (2*125242/262144) := by
  have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 2*125242/262144) 10
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith only [h]

/-- The shifted argument in the middle interval lies in one of the checked
cells and within `1/262144` of its logarithmic midpoint. -/
theorem midpoint_grid_cover {y : ℝ} (hlo : 40000000000000 ≤ y)
    (hhi : y ≤ 104000005600000) :
    ∃ j : ℕ, j < 125242 ∧
      (40000000000000 : ℝ)*exp (2*(j:ℝ)/262144) ≤ y ∧
      y < (40000000000000 : ℝ)*exp (2*((j:ℝ)+1)/262144) ∧
      |log y-(log 40000000000000+(2*(j:ℝ)+1)/262144)| ≤ 1/262144 := by
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) hlo
  let q := y/40000000000000
  have hq : 0 < q := by unfold q; positivity
  have hql : 1 ≤ q := by unfold q; rw [le_div_iff₀ (by norm_num)]; simpa
  have hqh : q < exp (2*125242/262144) := by
    unfold q
    rw [div_lt_iff₀ (by norm_num), mul_comm]
    exact hhi.trans_lt exp_end_lower
  have hl : 0 ≤ log q := log_nonneg hql
  have hh : log q < 2*125242/262144 := (log_lt_iff_lt_exp hq).2 hqh
  let u := 131072 * log q
  have hu : 0 ≤ u := by unfold u; positivity
  have huc : u < 125242 := by unfold u; linarith only [hh]
  let j := ⌊u⌋₊
  have hjl : (j : ℝ) ≤ u := Nat.floor_le hu
  have hjh : u < (j : ℝ) + 1 := Nat.lt_floor_add_one u
  have hj : j < 125242 := by exact_mod_cast hjl.trans_lt huc
  have heql : 2*(j : ℝ)/262144 ≤ log q := by dsimp [u] at hjl; linarith only [hjl]
  have heqh : log q < 2*((j : ℝ)+1)/262144 := by dsimp [u] at hjh; linarith only [hjh]
  have hleft := exp_le_exp.mpr heql
  have hright := exp_lt_exp.mpr heqh
  rw [exp_log hq] at hleft hright
  norm_num [q, le_div_iff₀, div_lt_iff₀, mul_comm] at hleft hright
  refine ⟨j, hj, ?_, ?_, ?_⟩
  · exact hleft
  · exact hright
  · have heq : log q = log y - log 40000000000000 := by
      unfold q
      rw [log_div hy.ne' (by norm_num)]
    rw [abs_le]
    constructor <;> linarith only [heq, heql, heqh]

theorem midpoint_log_bounded {y : ℝ} (hlo : 40000000000000 ≤ y)
    (hhi : y ≤ 104000005600000) : |log y| ≤ 33 := by
  have hy : 0 < y := lt_of_lt_of_le (by norm_num) hlo
  have h := log_le_log hy (hhi.trans (by norm_num : (104000005600000:ℝ) ≤ 2^47))
  rw [log_pow] at h
  rw [abs_of_nonneg (log_nonneg (by linarith only [hlo]))]
  have h' := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (by norm_num : (0:ℝ) ≤ 47)
  norm_num at h
  linarith only [h, h']

#print axioms midpoint_grid_cover
#print axioms midpoint_log_bounded

end MertensFullGrid
