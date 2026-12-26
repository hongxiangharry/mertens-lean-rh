import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

namespace MertensFullGrid

open Real

noncomputable def spectralConstant : ℝ :=
  log ((1550001 + 1/2) / π)^2 / (2*π) + 0.2462

theorem spectralConstant_le : spectralConstant ≤ 27.61 := by
  let q := (1550001 + 1/2) / (π * (2:ℝ)^19)
  have hq : 0 < q := by dsimp [q]; positivity
  have hqu : q ≤ 0.9415 := by
    dsimp [q]
    rw [div_le_iff₀ (by positivity)]
    norm_num
    linarith only [Real.pi_gt_d6]
  have hlog := Real.log_le_sub_one_of_pos hq
  have hr : (1550001 + 1/2) / π = (2:ℝ)^19*q := by
    dsimp [q]
    field_simp
  have hbig : log ((1550001 + 1/2) / π) ≤ 13.1113 := by
    rw [hr, log_mul (by positivity) hq.ne', log_pow]
    norm_num
    linarith only [hlog, hqu, Real.log_two_lt_d9]
  have hsmall : 0 ≤ log ((1550001 + 1/2) / π) := by
    apply log_nonneg
    rw [le_div_iff₀ Real.pi_pos]
    linarith only [Real.pi_lt_four]
  calc
    spectralConstant ≤ (13.1113 : ℝ)^2 / (2*π) + 0.2462 := by
      unfold spectralConstant
      exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ hsmall hbig 2)
        (by positivity : 0 ≤ 2*π)) le_rfl
    _ ≤ 27.61 := by
      have h := div_le_div_of_nonneg_left (show 0 ≤ (13.1113:ℝ)^2 by positivity)
        (show 0 < 2*3.141592 by norm_num : (0:ℝ) < 2*3.141592)
        (show (2*3.141592:ℝ) ≤ 2*π by linarith only [Real.pi_gt_d6])
      linarith only [h]

noncomputable def normalizedTarget (y : ℝ) : ℝ :=
  spectralConstant - (2964e-9 - 1/(1550001+1)) * √y +
    (spectralConstant+4-5600000+2964e-9*5600000)/√y +
    1550001*(2.309*5600000*(5600000-1)+536000*5600000)/(y*√y) -
    0.83865*√(1-5600000/y)

def expLower {𝕜 : Type*} [Field 𝕜] (z : 𝕜) : 𝕜 :=
  1+z+z^2/2+z^3/6+z^4/24+z^5/120

/-- Closed rational bound for a block of log-grid cells. The two parameters
are the endpoints of the interval for half the displacement in log-space. -/
def scalarCap {𝕜 : Type*} [Field 𝕜] (lo hi : 𝕜) : 𝕜 :=
  let sl := 6324555 * expLower lo
  let sh := 6324556 / (1-hi)
  2761/100 - (2964/10^9 - 1/(1550001+1))*sl +
    (2761/100+4-5600000+2964/10^9*5600000)/sh +
    1550001*(2309/1000*5600000*(5600000-1)+536000*5600000)/sl^3 -
    (83865/10^5)*(99999/10^5)

private theorem sqrt_grid (z : ℝ) :
    √(40000000000000 * exp (2*z)) = √40000000000000 * exp z := by
  rw [sqrt_mul (by norm_num), two_mul, exp_add, sqrt_mul_self (exp_pos _).le]

theorem normalizedTarget_le_cap {lo hi y : ℝ}
    (hlo : 0 ≤ lo) (hhi : hi ≤ 1/2)
    (hy₁ : 40000000000000 * exp (2*lo) ≤ y) (hy₂ : y ≤ 40000000000000 * exp (2*hi)) :
    normalizedTarget y ≤ scalarCap lo hi := by
  have hlohi : lo ≤ hi := by
    have h := le_of_mul_le_mul_left (hy₁.trans hy₂) (by norm_num : (0:ℝ) < 40000000000000)
    linarith only [(exp_le_exp.mp h)]
  have hy₀ : 40000000000000 ≤ y := by
    have h : 1 ≤ exp (2*lo) := Real.one_le_exp (by positivity)
    linarith only [hy₁, h]
  have hy : 0 < y := by linarith only [hy₀]
  have hroot : 0 < √y := sqrt_pos.mpr hy
  let sl := 6324555 * expLower lo
  let sh := 6324556 / (1-hi)
  have hsl : 0 < sl := by unfold sl expLower; positivity
  have hsh : 0 < sh := by unfold sh; apply div_pos <;> linarith only [hhi]
  have hrootl : sl ≤ √y := by
    have hs := le_sqrt_of_sq_le (by norm_num : (6324555:ℝ)^2 ≤ 40000000000000)
    have he : expLower lo ≤ exp lo := by
      have h := sum_le_exp_of_nonneg hlo 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at h
      simpa [expLower] using h
    calc
      _ ≤ √40000000000000 * exp lo :=
        mul_le_mul hs he (by unfold expLower; positivity) (sqrt_nonneg _)
      _ ≤ _ := sqrt_grid lo ▸ sqrt_le_sqrt hy₁
  have hrooth : √y ≤ sh := by
    have hs := (sqrt_le_left (by norm_num : (0:ℝ) ≤ 6324556)).2
      (by norm_num : (40000000000000:ℝ) ≤ 6324556^2)
    have he := exp_bound_div_one_sub_of_interval (hlo.trans hlohi) (by linarith only [hhi] : hi < 1)
    calc
      _ ≤ √40000000000000 * exp hi := by rw [← sqrt_grid]; exact sqrt_le_sqrt hy₂
      _ ≤ _ := by
        unfold sh
        rw [← mul_one_div]
        exact mul_le_mul hs he (exp_pos _).le (by norm_num)
  have hshift : 0.99999 ≤ √(1-5600000/y) := by
    apply le_sqrt_of_sq_le
    have h : 5600000/y ≤ (5600000:ℝ)/40000000000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hy₀
    linarith only [h]
  have hc₁ := mul_le_mul_of_nonneg_left hrootl
    (by norm_num : (0:ℝ) ≤ 2964e-9 - 1/(1550001+1))
  have hc₂ : (spectralConstant+4-5600000+2964e-9*5600000)/√y ≤
      (27.61+4-5600000+2964e-9*5600000)/sh := by
    have hm : spectralConstant+4-5600000+2964e-9*5600000 ≤
        27.61+4-5600000+2964e-9*5600000 := by
      exact add_le_add (sub_le_sub (add_le_add spectralConstant_le le_rfl) le_rfl) le_rfl
    refine (div_le_div_of_nonneg_right hm hroot.le).trans ?_
    have h := div_le_div_of_nonneg_left
      (by norm_num : (0:ℝ) ≤ -(27.61+4-5600000+2964e-9*5600000)) hroot hrooth
    simp only [neg_div] at h
    exact neg_le_neg_iff.mp h
  have hden : sl^3 ≤ y*√y := by
    have h := pow_le_pow_left₀ hsl.le hrootl 3
    rwa [show (√y)^3 = y*√y by rw [pow_succ, Real.sq_sqrt hy.le]] at h
  have hc₃ := div_le_div_of_nonneg_left
    (by norm_num : (0:ℝ) ≤ 1550001*(2.309*5600000*(5600000-1)+536000*5600000))
    (by positivity : 0 < sl^3) hden
  unfold normalizedTarget scalarCap
  change _ ≤ 2761/100 - (2964/10^9 - 1/(1550001+1))*sl +
    (2761/100+4-5600000+2964/10^9*5600000)/sh +
    1550001*(2309/1000*5600000*(5600000-1)+536000*5600000)/sl^3 -
    (83865/10^5)*(99999/10^5)
  have hc₄ := mul_le_mul_of_nonneg_left hshift (by norm_num : (0:ℝ) ≤ 0.83865)
  have h := sub_le_sub (add_le_add (add_le_add (sub_le_sub spectralConstant_le hc₁) hc₂) hc₃) hc₄
  norm_num at h ⊢
  exact h

/-- The rational test for a midpoint block at scale `2^60`. The two scalar
constants are the proposed lower bound on mass and upper bound on total loss. -/
def midpointCapGood (first stop : ℕ) (cap : ℤ) : Prop :=
  (cap : ℚ)/2^60 + scalarCap ((first : ℚ)/262144) ((stop : ℚ)/262144) + 19999/100000 ≤
    12885005/10^6 - 831884/10^6

instance (first stop : ℕ) (cap : ℤ) : Decidable (midpointCapGood first stop cap) := by
  unfold midpointCapGood
  infer_instance

theorem midpointCapGood_real {first stop : ℕ} {cap : ℤ} (h : midpointCapGood first stop cap) :
    (cap : ℝ)/2^60 + scalarCap ((first : ℝ)/262144) ((stop : ℝ)/262144) + 19999/100000 ≤
      12885005/10^6 - 831884/10^6 := by
  unfold midpointCapGood at h
  have hc := (Rat.cast_le (K := ℝ)).2 h
  simpa only [scalarCap, expLower, Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one] using hc

#print axioms spectralConstant_le
#print axioms normalizedTarget_le_cap
#print axioms midpointCapGood_real

end MertensFullGrid
