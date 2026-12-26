import SpectralGrid

namespace MertensFullGrid

open MertensKernel.Phase MertensAdaptive Complex
open scoped BigOperators

/-- Move the origin without changing the radix bins. The inverse shift is
absorbed in the coefficient before applying the transforms. -/
noncomputable def shiftedMoment {ι : Type*} (γ weight : ι → ℝ)
    (b c : ℝ) (bin : ι → ℕ) (p : ℕ) (i : ι) : ℂ :=
  taylorMoment γ weight b bin p i * unitPhase (-(bin i : ℝ)*Real.pi*c)

theorem taylor_at_shifted_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d j degree : ℕ) (γ weight : ι → ℝ) (bin : ι → ℕ) (b c : ℝ) :
    let v := gridOffset d j - c
    bucketTaylor weight γ (fun i => γ i - (bin i : ℝ)*Real.pi)
      (fun i => (bin i : ℤ)) Real.pi b v degree =
      ∑ p ∈ Finset.range degree, (v : ℂ)^p *
        radixDFT (2^d) (root d) (bucketMoment d bin (shiftedMoment γ weight b c bin p)) j := by
  dsimp only
  let v := gridOffset d j - c
  unfold bucketTaylor phaseTaylor
  simp_rw [Int.cast_natCast, Finset.mul_sum, radixDFT_bucketMoment]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold shiftedMoment taylorMoment
  change (weight i : ℂ) * unitPhase (γ i*b) * unitPhase ((bin i : ℝ)*Real.pi*v) *
    (((((γ i-(bin i:ℝ)*Real.pi)*v : ℝ) : ℂ)*I)^p/(p.factorial : ℂ)) = _
  have hphase : (bin i : ℝ)*Real.pi*v =
      (bin i : ℝ)*Real.pi*gridOffset d j+ (-(bin i : ℝ)*Real.pi*c) := by
    unfold v
    ring
  rw [hphase, unitPhase_add, show ((γ i-(bin i:ℝ)*Real.pi)*v : ℝ) =
    v*(γ i-(bin i:ℝ)*Real.pi) by ring, Complex.ofReal_mul, mul_assoc, mul_pow]
  ring

/-- The seven-moment computation uses `degree = 7` and `c = 1/2`.
This theorem gives the one-sided sine estimate from the seven enclosures;
the number of FFT stages may be chosen independently of the Taylor order. -/
theorem shifted_grid_sine_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d j degree : ℕ) (γ weight : ι → ℝ) (bin : ι → ℕ) (b c : ℝ)
    (rounded : ℕ → ℂ) (err : ℕ → ℝ) {R : ℝ}
    (hd : 0 < degree) (hR : R ≤ 1)
    (hres : ∀ i, |(γ i-(bin i:ℝ)*Real.pi)*(gridOffset d j-c)| ≤ R)
    (hfft : ∀ p < degree,
      ‖radixDFT (2^d) (root d) (bucketMoment d bin (shiftedMoment γ weight b c bin p)) j -
        rounded p‖ ≤ err p) :
    let v := gridOffset d j-c
    (∑ i, weight i * Real.sin (γ i*(b+v))) ≤
      (∑ p ∈ Finset.range degree, (v : ℂ)^p * rounded p).im +
      (∑ p ∈ Finset.range degree, |v|^p * err p) +
      (∑ i, |weight i|) * taylorAllowance degree R := by
  let v := gridOffset d j-c
  dsimp only
  let exactInput p :=
    radixDFT (2^d) (root d) (bucketMoment d bin (shiftedMoment γ weight b c bin p)) j
  have hsum :
      ‖(∑ p ∈ Finset.range degree, (v : ℂ)^p * exactInput p) -
        (∑ p ∈ Finset.range degree, (v : ℂ)^p * rounded p)‖ ≤
      ∑ p ∈ Finset.range degree, |v|^p * err p := by
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum (fun p hp => ?_)
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfft p (Finset.mem_range.mp hp)) (by positivity)
  have him := (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans hsum)
  rw [Complex.sub_im] at him
  apply sineSum_le_of_bucketTaylor weight γ (fun i => γ i - (bin i : ℝ)*Real.pi)
    (fun i => (bin i : ℤ)) Real.pi b v degree hd hR
  · intro i
    push_cast
    ring
  · exact hres
  · rw [taylor_at_shifted_grid]
    change (∑ p ∈ Finset.range degree, (v : ℂ)^p * exactInput p).im ≤ _
    linarith only [him]

#print axioms taylor_at_shifted_grid
#print axioms shifted_grid_sine_upper

end MertensFullGrid
