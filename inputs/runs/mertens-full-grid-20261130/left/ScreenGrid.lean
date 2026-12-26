import TiltedGridDFT

namespace MertensFullGrid.TiltedKernel

open MertensAdaptive MertensKernel.Phase
open scoped BigOperators

/-- Even carriers in the period-two transform are exactly the period-one
transform at half the length. This matches the fine left-band screening grid. -/
theorem screen_grid_even_carriers {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d j : ℕ) (bin : ι → ℕ) (coeff : ι → ℂ) :
    radixDFT (2^(d+1)) (root (d+1)) (bucketMoment (d+1) (fun i => 2*bin i) coeff) j =
      radixDFT (2^d) (root d) (bucketMoment d bin coeff) j := by
  rw [radixDFT_bucketMoment, radixDFT_bucketMoment]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 2
  unfold gridOffset
  rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- The fixed-point transform for the fine left grid only needs `2^d`
points per moment, with residual frequency `g - 2π·bin`. -/
theorem screen_signed_wave_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ) (b c : ℝ) (d j order : ℕ)
    (center : ℕ → ℂ) (err : ℕ → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hcap : R < (order+1 : ℝ))
    (hres : ∀ i, |residualFrequency g (fun k => 2*bin k) i*(gridOffset (d+1) j-c)| ≤ R)
    (hfft : ∀ p < order,
      ‖radixDFT (2^d) (root d)
        (bucketMoment d bin (signedMoment a g (fun i => 2*bin i) b c p)) j -
        center p‖ ≤ err p) :
    let v := gridOffset (d+1) j-c
    signedWave a g (b+v) ≤
      (∑ p ∈ Finset.range order, (v : ℂ)^p*center p).re +
      (∑ p ∈ Finset.range order, |v|^p*err p) +
      (∑ i, ‖a i‖)*((R^order/(order.factorial : ℝ))/(1-R/(order+1 : ℝ))) := by
  apply signed_wave_grid_upper_of_radius a g (fun i => 2*bin i) b c (d+1) j order
    center err hR hcap hres
  intro p hp
  rw [screen_grid_even_carriers]
  exact hfft p hp

#print axioms screen_grid_even_carriers
#print axioms screen_signed_wave_grid

end MertensFullGrid.TiltedKernel
