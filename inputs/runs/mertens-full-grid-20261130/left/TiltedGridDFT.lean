import TiltedInterpolation
import TiltedTaylor
import SpectralGrid

namespace MertensFullGrid.TiltedKernel

open MertensAdaptive MertensKernel.Phase Complex
open scoped BigOperators

noncomputable def residualFrequency {ι : Type*} (g : ι → ℝ) (bin : ι → ℕ) (i : ι) : ℝ :=
  g i - (bin i : ℝ)*Real.pi

noncomputable def signedMoment {ι : Type*} (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ)
    (b c : ℝ) (p : ℕ) (i : ι) : ℂ :=
  a i * unitPhase (g i*b) * unitPhase (-(bin i : ℝ)*Real.pi*c) *
    ((((residualFrequency g bin i : ℝ) : ℂ)*I)^p/(p.factorial : ℂ))

noncomputable def signedPolynomial {ι : Type*} [Fintype ι]
    (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ) (b v : ℝ) (order : ℕ) : ℂ :=
  ∑ i, a i * unitPhase (g i*b) * unitPhase ((bin i : ℝ)*Real.pi*v) *
    phaseTaylor order (residualFrequency g bin i*v)

/-- The real left-band spectrum uses complex coefficients. The same radix
transform acts on each complex moment after the carrier shift. -/
theorem signed_polynomial_dft {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ) (b c : ℝ) (d j order : ℕ) :
    signedPolynomial a g bin b (gridOffset d j-c) order =
      ∑ p ∈ Finset.range order, ((gridOffset d j-c : ℝ) : ℂ)^p *
        radixDFT (2^d) (root d) (bucketMoment d bin (signedMoment a g bin b c p)) j := by
  let v := gridOffset d j-c
  unfold signedPolynomial phaseTaylor
  simp_rw [Finset.mul_sum, radixDFT_bucketMoment]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold signedMoment
  change a i * unitPhase (g i*b) * unitPhase ((bin i : ℝ)*Real.pi*v) *
    ((((residualFrequency g bin i*v : ℝ) : ℂ)*I)^p/(p.factorial : ℂ)) = _
  have he : (bin i : ℝ)*Real.pi*v =
      (bin i : ℝ)*Real.pi*gridOffset d j + (-(bin i : ℝ)*Real.pi*c) := by
    unfold v
    ring
  have hv : (((residualFrequency g bin i*v : ℝ) : ℂ)*I) =
      (v : ℂ)*(((residualFrequency g bin i : ℝ) : ℂ)*I) := by
    push_cast
    ring
  rw [he, unitPhase_add, hv, mul_pow]
  ring

/-- A checked Taylor radius and checked moment transforms give an upper bound
on the signed spectrum at a node. The per-root remainder may come from any
kernel-checked estimate, including the geometric tail for radii above one. -/
theorem signed_wave_grid_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ) (b c : ℝ) (d j order : ℕ)
    (center : ℕ → ℂ) (err : ℕ → ℝ) {E : ℝ}
    (hphase : ∀ i, ‖unitPhase (residualFrequency g bin i*(gridOffset d j-c)) -
      phaseTaylor order (residualFrequency g bin i*(gridOffset d j-c))‖ ≤ E)
    (hfft : ∀ p < order,
      ‖radixDFT (2^d) (root d) (bucketMoment d bin (signedMoment a g bin b c p)) j -
        center p‖ ≤ err p) :
    let v := gridOffset d j-c
    signedWave a g (b+v) ≤
      (∑ p ∈ Finset.range order, (v : ℂ)^p*center p).re +
      (∑ p ∈ Finset.range order, |v|^p*err p) + (∑ i, ‖a i‖)*E := by
  let v := gridOffset d j-c
  let w : ℂ := ∑ i, a i * unitPhase (g i*(b+v))
  let q := signedPolynomial a g bin b v order
  let z : ℂ := ∑ p ∈ Finset.range order, (v : ℂ)^p*center p
  have hw : signedWave a g (b+v) = w.re := by
    unfold signedWave w unitPhase
    exact (map_sum Complex.reCLM _ _).symm
  have ht : ‖w-q‖ ≤ (∑ i, ‖a i‖)*E := by
    unfold w q signedPolynomial
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hsplit : g i*(b+v) =
        (g i*b+(bin i : ℝ)*Real.pi*v) + residualFrequency g bin i*v := by
      unfold residualFrequency
      ring
    rw [hsplit, unitPhase_add, unitPhase_add]
    have hfact : a i * ((unitPhase (g i*b)*unitPhase ((bin i : ℝ)*Real.pi*v)) *
        unitPhase (residualFrequency g bin i*v)) =
        (a i*unitPhase (g i*b)*unitPhase ((bin i : ℝ)*Real.pi*v)) *
          unitPhase (residualFrequency g bin i*v) := by ring
    rw [hfact, ← mul_sub, norm_mul]
    simp only [norm_mul, norm_unitPhase, mul_one]
    exact mul_le_mul_of_nonneg_left (hphase i) (norm_nonneg _)
  have hf : ‖q-z‖ ≤ ∑ p ∈ Finset.range order, |v|^p*err p := by
    unfold q z v
    rw [signed_polynomial_dft, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfft p (Finset.mem_range.mp hp)) (by positivity)
  have hr := (Complex.re_le_norm (w-q)).trans ht
  have hs := (Complex.re_le_norm (q-z)).trans hf
  rw [Complex.sub_re] at hr hs
  change signedWave a g (b+v) ≤ z.re + _ + _
  rw [hw]
  linarith only [hr, hs]

theorem signed_wave_grid_upper_of_radius {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ) (b c : ℝ) (d j order : ℕ)
    (center : ℕ → ℂ) (err : ℕ → ℝ) {R : ℝ}
    (hR : 0 ≤ R) (hcap : R < (order+1 : ℝ))
    (hres : ∀ i, |residualFrequency g bin i*(gridOffset d j-c)| ≤ R)
    (hfft : ∀ p < order,
      ‖radixDFT (2^d) (root d) (bucketMoment d bin (signedMoment a g bin b c p)) j -
        center p‖ ≤ err p) :
    let v := gridOffset d j-c
    signedWave a g (b+v) ≤
      (∑ p ∈ Finset.range order, (v : ℂ)^p*center p).re +
      (∑ p ∈ Finset.range order, |v|^p*err p) +
      (∑ i, ‖a i‖)*((R^order/(order.factorial : ℝ))/(1-R/(order+1 : ℝ))) :=
  signed_wave_grid_upper a g bin b c d j order center err
    (fun i => phase_taylor_geometric _ order hR hcap (hres i)) hfft

#print axioms signed_polynomial_dft
#print axioms signed_wave_grid_upper
#print axioms signed_wave_grid_upper_of_radius

end MertensFullGrid.TiltedKernel
