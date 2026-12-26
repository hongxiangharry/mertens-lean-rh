module
public import LeftBandBridge
@[expose] public section

namespace MertensFullGrid.LeftCert

open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel MertensFullGrid.Fast
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- Grid-to-interval interpolation on any sub-range `[loCell, hiCell)` with `loCell + 2 ≤ hiCell`. -/
theorem subband_interval_of_grid {ι : Type*} [Fintype ι] (a : ι → ℂ) (g : ι → ℝ)
    (b : ℝ) (d centerInt loCell hiCell : ℕ) (hcells : loCell + 2 ≤ hiCell)
    {M G u : ℝ} (hM : (∑ i, (g i) ^ 2 * ‖a i‖) ≤ M)
    (hgrid : ∀ j, loCell ≤ j → j < hiCell →
      signedWave a g (b + ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)) ≤ G)
    (hlo : b + ((loCell : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) ≤ u)
    (hhi : u ≤ b + (((hiCell - 1 : ℕ) : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)) :
    signedWave a g u ≤ G + M * (1 / ((2 ^ d : ℕ) : ℝ)) ^ 2 / 8 := by
  let b' : ℝ := b + ((loCell : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)
  refine band_interval_of_grid a g b' d 0 (hiCell - loCell) (by omega) hM ?_ ?_ ?_
  · intro j hj
    have hlo' : loCell ≤ loCell + j := Nat.le_add_right _ _
    have hhi' : loCell + j < hiCell := by omega
    have hpt : b' + ((j : ℝ) - (0 : ℕ)) / (2 ^ d : ℕ) =
        b + (((loCell + j : ℕ) : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) := by
      dsimp [b']
      push_cast
      ring
    rw [hpt]
    exact hgrid (loCell + j) hlo' hhi'
  · dsimp [b']
    simpa using hlo
  · dsimp [b']
    have hsub : ((hiCell - loCell - 1 : ℕ) : ℝ) = ((hiCell - 1 : ℕ) : ℝ) - (loCell : ℝ) := by
      have : hiCell - loCell - 1 + loCell = hiCell - 1 := by omega
      have hcast : ((hiCell - loCell - 1 + loCell : ℕ) : ℝ) = ((hiCell - 1 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at hcast
      linarith only [hcast]
    rw [hsub]
    have heq : b + ((loCell : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) +
        (((hiCell - 1 : ℕ) : ℝ) - (loCell : ℝ) - (0 : ℕ)) / (2 ^ d : ℕ) =
        b + (((hiCell - 1 : ℕ) : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) := by
      push_cast
      ring
    rw [heq]
    exact hhi

/-- Master analytic band assembly: combines bucket error, FFT enclosure, integer Horner check,
Taylor remainder, and second-derivative grid interpolation on `[loCell, hiCell)`. -/
theorem band_signedWave_upper
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ)
    (d centerInt loCell hiCell : ℕ) (hcells : loCell + 2 ≤ hiCell)
    (b : ℝ) (cap : ℤ)
    (fftInput : ℕ → ℕ → ℂ) (center : ℕ → ℕ → ℂ) (ref : ℕ → ℕ → ℤ)
    {vMax R massCap curvCap bucketErr fftErr : ℝ}
    (hvMax : 0 ≤ vMax) (hv1 : vMax ≤ 1)
    (hR : 0 ≤ R) (hRcap : R < 8)
    (hberr : 0 ≤ bucketErr) (hferr : 0 ≤ fftErr)
    (hvBound : ∀ j, loCell ≤ j → j < hiCell →
      |((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)| ≤ vMax)
    (hres : ∀ i, |residualFrequency g (fun k => 2 * bin k) i| * vMax ≤ R)
    (hmass : (∑ i, ‖a i‖) ≤ massCap)
    (hcurv : (∑ i, (g i) ^ 2 * ‖a i‖) ≤ curvCap)
    (hbucket : ∀ p < 7, ∀ j, loCell ≤ j → j < hiCell →
      ‖radixDFT (2 ^ d) (root d)
          (MertensAdaptive.bucketMoment d bin
            (signedMoment a g (fun k => 2 * bin k) b ((centerInt : ℝ) / (2 ^ d : ℕ)) p)) j -
        radixDFT (2 ^ d) (root d) (fftInput p) j‖ ≤ bucketErr)
    (hfft : ∀ p < 7, ∀ j, loCell ≤ j → j < hiCell →
      ‖radixDFT (2 ^ d) (root d) (fftInput p) j - center j p‖ ≤ fftErr)
    (href : ∀ p < 7, ∀ j, loCell ≤ j → j < hiCell →
      (center j p).re = (ref j p : ℝ) / (2 ^ 60 : ℕ))
    (hhorner : ∀ j, loCell ≤ j → j < hiCell →
      hornerInt (2 ^ d) ((j : ℤ) - (centerInt : ℤ)) 7 (ref j) ≤ cap)
    {u : ℝ}
    (hlo : b + ((loCell : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) ≤ u)
    (hhi : u ≤ b + (((hiCell - 1 : ℕ) : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)) :
    signedWave a g u ≤
      (cap : ℝ) / (2 ^ 60 : ℕ) + (7 : ℝ) / (2 ^ 60 : ℕ) +
      (∑ p ∈ Finset.range 7, vMax ^ p * (bucketErr + fftErr)) +
      massCap * ((R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / 8)) +
      curvCap * (1 / ((2 ^ d : ℕ) : ℝ)) ^ 2 / 8 := by
  have hgrid : ∀ j, loCell ≤ j → j < hiCell →
      signedWave a g (b + ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)) ≤
        (cap : ℝ) / (2 ^ 60 : ℕ) + (7 : ℝ) / (2 ^ 60 : ℕ) +
        (∑ p ∈ Finset.range 7, vMax ^ p * (bucketErr + fftErr)) +
        massCap * ((R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / 8)) := by
    intro j hjlo hjhi
    let c : ℝ := (centerInt : ℝ) / (2 ^ d : ℕ)
    have hv_eq : gridOffset (d + 1) j - c = ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) := by
      rw [gridOffset_succ_eq]
      dsimp [c]
      ring
    have hv_int : ((((j : ℤ) - (centerInt : ℤ) : ℤ) : ℝ) / (2 ^ d : ℕ)) =
        ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) := by
      push_cast
      rfl
    have hv_le : |gridOffset (d + 1) j - c| ≤ vMax := by
      rw [hv_eq]
      exact hvBound j hjlo hjhi
    have hscreen := screen_signed_wave_grid a g bin b c d j 7 (center j)
      (fun _ => bucketErr + fftErr) hR (by norm_num; linarith)
      (fun i => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)).trans (hres i))
      (fun p hp => by
        have h1 := hbucket p hp j hjlo hjhi
        have h2 := hfft p hp j hjlo hjhi
        exact (norm_sub_le_norm_sub_add_norm_sub _ (radixDFT (2 ^ d) (root d) (fftInput p) j) _).trans
          (add_le_add h1 h2))
    dsimp only at hscreen
    rw [hv_eq] at hscreen
    have hhorner_real := real_horner_upper
      (n := 2 ^ d) (s := 2 ^ 60) (by positivity) (by positivity)
      ((j : ℤ) - (centerInt : ℤ)) cap 7 (ref j) (center j)
      (by rw [hv_int]; exact (hvBound j hjlo hjhi).trans hv1)
      (fun p hp => href p hp j hjlo hjhi)
      (hhorner j hjlo hjhi)
    rw [hv_int] at hhorner_real
    have herr_sum : (∑ p ∈ Finset.range 7, |((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)| ^ p * (bucketErr + fftErr)) ≤
        ∑ p ∈ Finset.range 7, vMax ^ p * (bucketErr + fftErr) := by
      refine Finset.sum_le_sum fun p _ => ?_
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hvBound j hjlo hjhi) p)
        (add_nonneg hberr hferr)
    have htail_nonneg : 0 ≤ (R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / 8) := by
      have h1 : 0 < 1 - R / 8 := by linarith
      have h2 : 0 ≤ R ^ 7 := pow_nonneg hR 7
      have h3 : 0 ≤ (Nat.factorial 7 : ℝ) := Nat.cast_nonneg _
      exact div_nonneg (div_nonneg h2 h3) h1.le
    have htail_le : (∑ i, ‖a i‖) * ((R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / ((7 : ℕ) + 1 : ℝ))) ≤
        massCap * ((R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / 8)) := by
      have h71 : ((7 : ℕ) + 1 : ℝ) = 8 := by norm_num
      rw [h71]
      exact mul_le_mul_of_nonneg_right hmass htail_nonneg
    norm_num only [Nat.cast_ofNat] at hhorner_real hscreen ⊢
    linarith only [hscreen, hhorner_real, herr_sum, htail_le]
  exact (subband_interval_of_grid a g b d centerInt loCell hiCell hcells hcurv hgrid hlo hhi).trans
    (by linarith)

#print axioms subband_interval_of_grid
#print axioms band_signedWave_upper

end MertensFullGrid.LeftCert
