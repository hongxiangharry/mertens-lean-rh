import FixedRadix

namespace MertensAdaptive

open MertensKernel.Phase Complex
open scoped BigOperators

private theorem unitPhase_nat (x : ℝ) (n : ℕ) :
    unitPhase x ^ n = unitPhase ((n : ℝ) * x) := by
  unfold unitPhase
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

theorem root_period (d : ℕ) : root d ^ (2^d : ℕ) = 1 := by
  unfold root
  rw [unitPhase_nat]
  have h : ((2^d : ℕ) : ℝ) * (2*Real.pi/(2:ℝ)^d) = 2*Real.pi := by
    push_cast
    field_simp
  rw [h]
  simp [unitPhase]

noncomputable def gridOffset (d j : ℕ) : ℝ := (2*(j : ℝ))/(2 : ℝ)^d

private theorem bin_phase (d j m : ℕ) :
    root d^((m % 2^d)*j) = unitPhase ((m : ℝ)*Real.pi*gridOffset d j) := by
  let N := (2^d : ℕ)
  have hdecomp : m*j = (m % N)*j + N*((m/N)*j) := by
    conv_lhs => rw [← Nat.mod_add_div m N]
    ring
  have hreduce : root d^(m*j) = root d^((m % N)*j) := by
    rw [hdecomp, pow_add, pow_mul (root d) N _, show root d^N = 1 from root_period d,
      one_pow, mul_one]
  change root d^((m % N)*j) = _
  rw [← hreduce]
  unfold root
  rw [unitPhase_nat]
  unfold gridOffset
  congr 1
  push_cast
  ring

/-- Coefficients are grouped by the radix bin. Large positive frequencies wrap
around modulo the grid length, including frequencies above the Nyquist bin. -/
noncomputable def bucketMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (bin : ι → ℕ) (c : ι → ℂ) (q : ℕ) : ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i => bin i % 2^d = q), c i

theorem radixDFT_bucketMoment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d j : ℕ) (bin : ι → ℕ) (c : ι → ℂ) :
    radixDFT (2^d) (root d) (bucketMoment d bin c) j =
      ∑ i, c i * unitPhase ((bin i : ℝ)*Real.pi*gridOffset d j) := by
  unfold radixDFT bucketMoment
  let image := fun i : ι => bin i % 2^d
  have hm (i : ι) (_ : i ∈ Finset.univ) : image i ∈ Finset.range (2^d) :=
    Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  calc
    _ = ∑ q ∈ Finset.range (2^d),
        ∑ i ∈ Finset.univ.filter (fun i => image i = q), c i * root d^(q*j) := by
      simp only [Finset.sum_mul, image]
    _ = ∑ i, c i * root d^(image i*j) := by
      rw [← Finset.sum_fiberwise_of_maps_to hm]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])
    _ = _ := Finset.sum_congr rfl (fun i _ => by rw [show image i = _ from rfl, bin_phase])

noncomputable def taylorMoment {ι : Type*} (γ weight : ι → ℝ) (b : ℝ)
    (bin : ι → ℕ) (p : ℕ) (i : ι) : ℂ :=
    (weight i : ℂ) * unitPhase (γ i*b) *
      ((((γ i - (bin i : ℝ)*Real.pi : ℝ) : ℂ)*I)^p/(p.factorial : ℂ))

/-- The actual DFTs of the bucket vectors evaluate the Taylor polynomial at
the log grid, before the uniform Taylor and rounding error allowances. -/
theorem taylor_at_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d j degree : ℕ) (γ weight : ι → ℝ) (bin : ι → ℕ) (b : ℝ) :
    bucketTaylor weight γ (fun i => γ i - (bin i : ℝ)*Real.pi)
      (fun i => (bin i : ℤ)) Real.pi b (gridOffset d j) degree =
      ∑ p ∈ Finset.range degree, (gridOffset d j : ℂ)^p *
        radixDFT (2^d) (root d) (bucketMoment d bin (taylorMoment γ weight b bin p)) j := by
  unfold bucketTaylor phaseTaylor
  simp_rw [Int.cast_natCast, Finset.mul_sum, radixDFT_bucketMoment]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold taylorMoment
  rw [show ((γ i-(bin i:ℝ)*Real.pi) * gridOffset d j : ℝ) =
      gridOffset d j * (γ i-(bin i:ℝ)*Real.pi) by ring, Complex.ofReal_mul, mul_assoc, mul_pow]
  ring

/-- Sum the individual DFT norm error bounds and convert them to a bound on the sine sum. -/
theorem grid_sine_upper {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d j degree : ℕ) (γ weight : ι → ℝ) (bin : ι → ℕ) (b : ℝ)
    (rounded : ℕ → ℂ) (err : ℕ → ℝ) {R : ℝ}
    (hd : 0 < degree) (hR : R ≤ 1)
    (hres : ∀ i, |(γ i-(bin i:ℝ)*Real.pi)*gridOffset d j| ≤ R)
    (hfft : ∀ p < degree,
      ‖radixDFT (2^d) (root d) (bucketMoment d bin (taylorMoment γ weight b bin p)) j - rounded p‖ ≤ err p) :
    (∑ i, weight i * Real.sin (γ i*(b+gridOffset d j))) ≤
      (∑ p ∈ Finset.range degree, (gridOffset d j : ℂ)^p * rounded p).im +
      (∑ p ∈ Finset.range degree, |gridOffset d j|^p * err p) +
      (∑ i, |weight i|) * taylorAllowance degree R := by
  let v := gridOffset d j
  let exactInput p := radixDFT (2^d) (root d) (bucketMoment d bin (taylorMoment γ weight b bin p)) j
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
  · rw [taylor_at_grid]
    change (∑ p ∈ Finset.range degree, (v : ℂ)^p * exactInput p).im ≤ _
    linarith only [him]

#print axioms radixDFT_bucketMoment
#print axioms taylor_at_grid
#print axioms grid_sine_upper

end MertensAdaptive
