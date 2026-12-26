module
public import LeftFFTBridge
public import LeftHornerCheck
public import LeftCoeffBucket
public import ScreenHorner
public import ScreenGrid
public import TiltedDirectTail
public import TiltedShell
@[expose] public section

namespace MertensFullGrid.LeftCert

open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel MertensFullGrid.Fast
open MertensFullGrid.TiltedKernel.Cutoff1240000
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- Direct-tail `psi` bound at any threshold `lowRoot^2 ≤ x` with `10^12 ≤ x`. -/
theorem psi_bound_of_direct_screen_at (hRH : RiemannHypothesis) {x lowRoot W : ℝ}
    (hx : 10 ^ 12 ≤ x) (hlow : 0 < lowRoot) (hr : lowRoot ^ 2 ≤ x)
    (hW : (∑' z : MertensAdaptive.FixedBox.Low screenHeight, tiltedTerm width x z.val).re ≤ W)
    (hbudget : (W + 1.043) + 8 / lowRoot ≤ (2964e-9 - 2 * (486e-8) / 5) * lowRoot + 0.83865) :
    x - Chebyshev.psi x ≤ 2964e-9 * x + 0.83865 * Real.sqrt x :=
  psi_bound_fromSignedBudget hRH hx hlow hr (direct_signed_sum_bound hRH hx hW) hbudget

/-- Band 1 (`x ≥ 2·10^12`): low-spectrum budget `1.235`. -/
theorem psi_bound_of_wide_direct_screen (hRH : RiemannHypothesis) {x : ℝ} (hx : 2 * 10 ^ 12 ≤ x)
    (hW : (∑' z : MertensAdaptive.FixedBox.Low screenHeight, tiltedTerm width x z.val).re ≤ 1.235) :
    x - Chebyshev.psi x ≤ 2964e-9 * x + 0.83865 * Real.sqrt x :=
  psi_bound_of_direct_screen_at hRH (by linarith) (by norm_num : (0 : ℝ) < 1414213)
    ((by norm_num : (1414213 : ℝ) ^ 2 ≤ 2 * 10 ^ 12).trans hx) hW (by norm_num)

/-- Band 2 (`x ≥ 5.428·10^12`): low-spectrum budget `2.170`. -/
theorem psi_bound_of_band2_direct_screen (hRH : RiemannHypothesis) {x : ℝ} (hx : 5428 * 10 ^ 9 ≤ x)
    (hW : (∑' z : MertensAdaptive.FixedBox.Low screenHeight, tiltedTerm width x z.val).re ≤ 2.170) :
    x - Chebyshev.psi x ≤ 2964e-9 * x + 0.83865 * Real.sqrt x :=
  psi_bound_of_direct_screen_at hRH (by linarith) (by norm_num : (0 : ℝ) < 2329806)
    ((by norm_num : (2329806 : ℝ) ^ 2 ≤ 5428 * 10 ^ 9).trans hx) hW (by norm_num)

/-- Band 3 (`x ≥ 1.473·10^13`): low-spectrum budget `3.700`. -/
theorem psi_bound_of_band3_direct_screen (hRH : RiemannHypothesis) {x : ℝ} (hx : 1473 * 10 ^ 10 ≤ x)
    (hW : (∑' z : MertensAdaptive.FixedBox.Low screenHeight, tiltedTerm width x z.val).re ≤ 3.700) :
    x - Chebyshev.psi x ≤ 2964e-9 * x + 0.83865 * Real.sqrt x :=
  psi_bound_of_direct_screen_at hRH (by linarith) (by norm_num : (0 : ℝ) < 3837968)
    ((by norm_num : (3837968 : ℝ) ^ 2 ≤ 1473 * 10 ^ 10).trans hx) hW (by norm_num)

theorem gridOffset_succ_eq (d j : ℕ) :
    gridOffset (d + 1) j = (j : ℝ) / (2 ^ d : ℕ) := by
  unfold gridOffset
  rw [pow_succ, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- Given a uniform upper bound `G` on `signedWave a g` at all gridpoints
`b + (j - centerInt) / 2^d` for `j < cells` (with `2 ≤ cells`), interpolation
extends the bound to every real `u` in the covered interval. -/
theorem band_interval_of_grid {ι : Type*} [Fintype ι] (a : ι → ℂ) (g : ι → ℝ)
    (b : ℝ) (d centerInt cells : ℕ) (hcells : 2 ≤ cells)
    {M G u : ℝ} (hM : (∑ i, (g i) ^ 2 * ‖a i‖) ≤ M)
    (hgrid : ∀ j < cells, signedWave a g (b + ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)) ≤ G)
    (hlo : b - (centerInt : ℝ) / (2 ^ d : ℕ) ≤ u)
    (hhi : u ≤ b + (((cells - 1 : ℕ) : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)) :
    signedWave a g u ≤ G + M * (1 / ((2 ^ d : ℕ) : ℝ)) ^ 2 / 8 := by
  let N : ℝ := (2 ^ d : ℕ)
  have hN : 0 < N := by dsimp [N]; positivity
  let t : ℝ := (u - b) * N + (centerInt : ℝ)
  have ht0 : 0 ≤ t := by
    dsimp [t]
    have h1 : -((centerInt : ℝ) / N) ≤ u - b := by linarith only [hlo]
    have h2 := mul_le_mul_of_nonneg_right h1 hN.le
    rw [neg_mul, div_mul_cancel₀ _ hN.ne'] at h2
    linarith only [h2]
  have ht1 : t ≤ ((cells - 1 : ℕ) : ℝ) := by
    dsimp [t]
    have h1 : u - b ≤ (((cells - 1 : ℕ) : ℝ) - (centerInt : ℝ)) / N := by linarith only [hhi]
    have h2 := mul_le_mul_of_nonneg_right h1 hN.le
    rw [div_mul_cancel₀ _ hN.ne'] at h2
    linarith only [h2]
  let j₀ : ℕ := min (Nat.floor t) (cells - 2)
  have hj₀_lt : j₀ + 1 < cells := by
    dsimp [j₀]
    omega
  have hj₀_le : (j₀ : ℝ) ≤ t := by
    dsimp [j₀]
    have hf : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
    have hmin : ((min (Nat.floor t) (cells - 2) : ℕ) : ℝ) ≤ (Nat.floor t : ℝ) := by
      exact_mod_cast Nat.min_le_left (Nat.floor t) (cells - 2)
    exact hmin.trans hf
  have ht_le_succ : t ≤ ((j₀ + 1 : ℕ) : ℝ) := by
    dsimp [j₀]
    by_cases hlt : Nat.floor t ≤ cells - 2
    · rw [min_eq_left hlt, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right (by omega : cells - 2 ≤ Nat.floor t)]
      have he : cells - 2 + 1 = cells - 1 := by omega
      rw [he]
      exact ht1
  let l : ℝ := b + ((j₀ : ℝ) - (centerInt : ℝ)) / N
  let r : ℝ := b + (((j₀ + 1 : ℕ) : ℝ) - (centerInt : ℝ)) / N
  have hlu : l ≤ u := by
    dsimp [l, t] at hj₀_le ⊢
    have h1 : (j₀ : ℝ) - (centerInt : ℝ) ≤ (u - b) * N := by linarith only [hj₀_le]
    have h2 := (div_le_iff₀ hN).2 h1
    linarith only [h2]
  have hur : u ≤ r := by
    dsimp [r, t] at ht_le_succ ⊢
    have h1 : (u - b) * N ≤ ((j₀ + 1 : ℕ) : ℝ) - (centerInt : ℝ) := by linarith only [ht_le_succ]
    have h2 := (le_div_iff₀ hN).2 h1
    linarith only [h2]
  have hrl : r - l = 1 / N := by
    dsimp [l, r]
    push_cast
    field_simp [hN.ne']
    ring
  have hinterp := interpolate_signed_wave a g hM hlu hur
  rw [hrl] at hinterp
  have hmax : max (signedWave a g l) (signedWave a g r) ≤ G :=
    max_le (hgrid j₀ (by omega)) (hgrid (j₀ + 1) hj₀_lt)
  linarith only [hinterp, hmax]

#print axioms psi_bound_of_wide_direct_screen
#print axioms band_interval_of_grid

end MertensFullGrid.LeftCert
