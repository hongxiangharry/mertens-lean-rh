import Mathlib

/-! Taylor truncation and regrouping for a finite weighted sine transform. -/

namespace MertensKernel.Phase

open Complex
open scoped BigOperators

noncomputable def unitPhase (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

@[simp] theorem norm_unitPhase (s : ℝ) : ‖unitPhase s‖ = 1 := by
  simp [unitPhase, Complex.norm_exp]

theorem unitPhase_add (a b : ℝ) : unitPhase (a+b) = unitPhase a * unitPhase b := by
  simp [unitPhase, Complex.ofReal_add, add_mul, Complex.exp_add]

noncomputable def phaseTaylor (d : ℕ) (s : ℝ) : ℂ :=
  ∑ j ∈ Finset.range d, ((s : ℂ) * Complex.I)^j / (j.factorial : ℂ)

noncomputable def taylorAllowance (d : ℕ) (R : ℝ) : ℝ :=
  R^d * ((d.succ : ℝ) * ((d.factorial : ℝ) * (d : ℝ))⁻¹)

/-- Bin each frequency as an integer multiple of the spacing plus a small residual.
The bin phase is evaluated exactly here, with only the residual phase truncated. -/
noncomputable def bucketTaylor {ι : Type*} [Fintype ι] (weight γ r : ι → ℝ)
    (m : ι → ℤ) (spacing b v : ℝ) (d : ℕ) : ℂ :=
  ∑ i, (weight i : ℂ) * unitPhase (γ i * b) * unitPhase ((m i : ℝ) * spacing * v) *
    phaseTaylor d (r i * v)

/-- The Taylor error is the sum of the absolute weights times a uniform residual allowance. -/
theorem bucketTaylor_error {ι : Type*} [Fintype ι] (weight γ r : ι → ℝ)
    (m : ι → ℤ) (spacing b v : ℝ) (d : ℕ) (hd : 0 < d)
    {R : ℝ} (hR : R ≤ 1) (hf : ∀ i, γ i = (m i : ℝ) * spacing + r i)
    (hres : ∀ i, |r i * v| ≤ R) :
    ‖(∑ i, (weight i : ℂ) * unitPhase (γ i*(b+v))) - bucketTaylor weight γ r m spacing b v d‖ ≤
      (∑ i, |weight i|) * taylorAllowance d R := by
  unfold bucketTaylor
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let c : ℂ := (weight i : ℂ) * unitPhase (γ i*b) * unitPhase ((m i : ℝ)*spacing*v)
  have he : γ i*(b+v) = (γ i*b+(m i : ℝ)*spacing*v) + r i*v := by
    calc
      _ = γ i*b+γ i*v := by ring
      _ = _ := by rw [show γ i*v = _ from congrArg (fun x : ℝ => x*v) (hf i)]; ring
  rw [he, unitPhase_add, unitPhase_add]
  have he' : (weight i : ℂ) * (unitPhase (γ i*b) * unitPhase ((m i : ℝ)*spacing*v) *
      unitPhase (r i*v)) = c * unitPhase (r i*v) := by dsimp [c]; ring
  rw [he']
  change ‖c * unitPhase (r i*v) - c * phaseTaylor d (r i*v)‖ ≤ _
  rw [← mul_sub, norm_mul]
  have hc : ‖c‖ = |weight i| := by simp [c, Complex.norm_real, Real.norm_eq_abs]
  rw [hc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hz : ‖((r i*v : ℝ) : ℂ) * Complex.I‖ ≤ R := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hres i
  refine (Complex.exp_bound (hz.trans hR) hd).trans ?_
  unfold taylorAllowance
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)

/-- Interpret the imaginary part of the truncated transform as an upper bound on the
real sine sum, with the Taylor error added. -/
theorem sineSum_le_of_bucketTaylor {ι : Type*} [Fintype ι] (weight γ r : ι → ℝ)
    (m : ι → ℤ) (spacing b v : ℝ) (d : ℕ) (hd : 0 < d)
    {R upper : ℝ} (hR : R ≤ 1) (hf : ∀ i, γ i = (m i : ℝ) * spacing + r i)
    (hres : ∀ i, |r i * v| ≤ R)
    (hu : (bucketTaylor weight γ r m spacing b v d).im ≤ upper) :
    (∑ i, weight i * Real.sin (γ i * (b+v))) ≤ upper + (∑ i, |weight i|) * taylorAllowance d R := by
  have h := bucketTaylor_error weight γ r m spacing b v d hd hR hf hres
  let f : ℂ := ∑ i, (weight i : ℂ) * unitPhase (γ i*(b+v))
  let g := bucketTaylor weight γ r m spacing b v d
  have him := (le_abs_self (f-g).im).trans ((Complex.abs_im_le_norm _).trans h)
  have hs : f.im = ∑ i, weight i * Real.sin (γ i*(b+v)) := by
    change Complex.imCLM (∑ i, (weight i : ℂ) * unitPhase (γ i*(b+v))) = _
    rw [map_sum]
    simp only [Complex.imCLM_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, unitPhase, Complex.exp_ofReal_mul_I_im]
  rw [Complex.sub_im, hs] at him
  change g.im ≤ upper at hu
  linarith only [him, hu]

/-- Reorder residual polynomials into separate transforms of the bucket moments. -/
theorem regroupMoments {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (bucket : ι → κ) (moment : ι → ℕ → ℂ) (twiddle : κ → ℂ) (v : ℂ) (d : ℕ) :
    (∑ i, twiddle (bucket i) * (∑ j ∈ Finset.range d, v^j * moment i j)) =
      ∑ j ∈ Finset.range d, v^j * (∑ q, twiddle q *
        (∑ i ∈ Finset.univ.filter (fun i => bucket i = q), moment i j)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [mul_left_comm (twiddle _) (v^j), ← Finset.mul_sum]
  congr 1
  rw [← Finset.sum_fiberwise_of_maps_to (fun i (_ : i ∈ Finset.univ) => Finset.mem_univ (bucket i))]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2])

/-- Express the truncated phase sum as transforms of coefficients independent of `v`. -/
theorem bucketTaylor_eq_moments {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (weight γ r : ι → ℝ) (bucket : ι → κ) (freq : κ → ℤ) (spacing b v : ℝ) (d : ℕ) :
    bucketTaylor weight γ r (freq ∘ bucket) spacing b v d =
      ∑ j ∈ Finset.range d, (v : ℂ)^j * (∑ q : κ, unitPhase ((freq q : ℝ) * spacing * v) *
        (∑ i ∈ Finset.univ.filter (fun i => bucket i = q),
          (weight i : ℂ) * unitPhase (γ i*b) * ((((r i : ℝ) : ℂ) * I)^j / (j.factorial : ℂ)))) := by
  rw [← regroupMoments]
  unfold bucketTaylor phaseTaylor
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Function.comp_apply, Complex.ofReal_mul]
  rw [show (r i : ℂ) * (v : ℂ) * I = (v : ℂ) * ((r i : ℂ) * I) by ring, mul_pow]
  ring

/-- Propagate input, twiddle, and rounding errors across a radix-two butterfly. -/
theorem butterfly_error {a b A B w W x y : ℂ} {ea eb ew rounding : ℝ}
    (hw : ‖w‖ = 1) (ha : ‖a-A‖ ≤ ea) (hb : ‖b-B‖ ≤ eb) (hW : ‖w-W‖ ≤ ew)
    (hx : ‖(A+W*B)-x‖ ≤ rounding) (hy : ‖(A-W*B)-y‖ ≤ rounding) :
    ‖(a+w*b)-x‖ ≤ ea + eb + ew * ‖B‖ + rounding ∧
    ‖(a-w*b)-y‖ ≤ ea + eb + ew * ‖B‖ + rounding := by
  have hprod : ‖w*b-W*B‖ ≤ eb + ew * ‖B‖ := by
    rw [show w*b-W*B = w*(b-B)+(w-W)*B by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hw, one_mul]
    exact add_le_add hb (mul_le_mul_of_nonneg_right hW (norm_nonneg _))
  have hadd : ‖(a+w*b)-(A+W*B)‖ ≤ ea + (eb + ew*‖B‖) := by
    rw [show (a+w*b)-(A+W*B) = (a-A)+(w*b-W*B) by ring]
    exact (norm_add_le _ _).trans (add_le_add ha hprod)
  have hsub : ‖(a-w*b)-(A-W*B)‖ ≤ ea + (eb + ew*‖B‖) := by
    rw [show (a-w*b)-(A-W*B) = (a-A)-(w*b-W*B) by ring]
    exact (norm_sub_le _ _).trans (add_le_add ha hprod)
  have hp := dist_triangle (a+w*b) (A+W*B) x
  have hn := dist_triangle (a-w*b) (A-W*B) y
  simp only [dist_eq_norm] at hp hn
  constructor <;> linarith only [hp, hn, hadd, hsub, hx, hy]

/-- The positive-sign discrete transform, with the primitive phase supplied explicitly. -/
noncomputable def radixDFT (n : ℕ) (w : ℂ) (f : ℕ → ℂ) (j : ℕ) : ℂ :=
  ∑ a ∈ Finset.range n, f a * w^(a*j)

private lemma sum_range_even_odd {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ a ∈ Finset.range (2*n), f a) = ∑ a ∈ Finset.range n, (f (2*a) + f (2*a+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [Finset.sum_range_succ]
    exact add_assoc ..

/-- Decimation in time for the exact discrete transform. -/
theorem radixDFT_split (n j : ℕ) (w : ℂ) (f : ℕ → ℂ) :
    radixDFT (2*n) w f j = radixDFT n (w^2) (fun a => f (2*a)) j +
      w^j * radixDFT n (w^2) (fun a => f (2*a+1)) j := by
  unfold radixDFT
  rw [sum_range_even_odd, Finset.sum_add_distrib, Finset.mul_sum]
  have he (a : ℕ) : w^(2*a*j) = (w^2)^(a*j) := by
    rw [show 2*a*j = 2*(a*j) by ring, pow_mul]
  have ho (a : ℕ) : w^((2*a+1)*j) = (w^2)^(a*j)*w^j := by
    rw [show (2*a+1)*j = 2*a*j+j by ring, pow_add, he]
  simp only [he, ho]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- The two transforms of half length yield the two output bins of a radix-two butterfly. -/
theorem radixDFT_butterfly (n j : ℕ) (w : ℂ) (f : ℕ → ℂ) (hw : w^n = -1) :
    let a := radixDFT n (w^2) (fun i => f (2*i)) j
    let b := radixDFT n (w^2) (fun i => f (2*i+1)) j
    radixDFT (2*n) w f j = a+w^j*b ∧ radixDFT (2*n) w f (j+n) = a-w^j*b := by
  dsimp only
  have h2 : (w^2)^n = 1 := by rw [← pow_mul, Nat.mul_comm 2 n, pow_mul, hw]; norm_num
  have hperiod (g : ℕ → ℂ) : radixDFT n (w^2) g (j+n) = radixDFT n (w^2) g j := by
    unfold radixDFT
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Nat.mul_add, pow_add, Nat.mul_comm a n, pow_mul (w^2) n a, h2, one_pow, mul_one]
  refine ⟨radixDFT_split n j w f, ?_⟩
  rw [radixDFT_split, hperiod, hperiod, pow_add, hw]
  ring

/-- A positive-sign primitive angle supplies the half-period hypothesis. -/
theorem unitPhase_half_period {n : ℕ} (hn : 0 < n) :
    unitPhase (Real.pi/(n:ℝ))^n = -1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (s : ℝ) : unitPhase ((n:ℝ)*s) = unitPhase s ^ n := by
    unfold unitPhase
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]
  rw [← he, show (n:ℝ)*(Real.pi/(n:ℝ)) = Real.pi by field_simp [hn']]
  exact Complex.exp_pi_mul_I

/-- A complex number whose components, operations and error guards are rational. -/
structure ComplexRat where
  re : ℚ
  im : ℚ

noncomputable def ComplexRat.toComplex (z : ComplexRat) : ℂ :=
  ⟨(z.re : ℝ), (z.im : ℝ)⟩

def ComplexRat.add (x y : ComplexRat) : ComplexRat := ⟨x.re+y.re, x.im+y.im⟩

def ComplexRat.sub (x y : ComplexRat) : ComplexRat := ⟨x.re-y.re, x.im-y.im⟩

def ComplexRat.mul (x y : ComplexRat) : ComplexRat :=
  ⟨x.re*y.re-x.im*y.im, x.re*y.im+x.im*y.re⟩

def ComplexRat.squareNorm (x : ComplexRat) : ℚ := x.re^2 + x.im^2

private theorem ComplexRat.toComplex_add (x y : ComplexRat) :
    (x.add y).toComplex = x.toComplex + y.toComplex := by
  apply Complex.ext <;> simp [ComplexRat.toComplex, ComplexRat.add]

private theorem ComplexRat.toComplex_sub (x y : ComplexRat) :
    (x.sub y).toComplex = x.toComplex - y.toComplex := by
  apply Complex.ext <;> simp [ComplexRat.toComplex, ComplexRat.sub]

private theorem ComplexRat.toComplex_mul (x y : ComplexRat) :
    (x.mul y).toComplex = x.toComplex * y.toComplex := by
  apply Complex.ext <;> simp [ComplexRat.toComplex, ComplexRat.mul]

private theorem ComplexRat.norm_le {x : ComplexRat} {bound : ℚ}
    (hpos : 0 ≤ bound) (h : x.squareNorm ≤ bound^2) : ‖x.toComplex‖ ≤ (bound : ℝ) := by
  apply (sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hpos)).mp
  rw [Complex.sq_norm]
  have he : Complex.normSq x.toComplex = (x.squareNorm : ℝ) := by
    simp [Complex.normSq, ComplexRat.toComplex, ComplexRat.squareNorm, pow_two]
  rw [he]
  exact_mod_cast h

/-- The rational checker tests squared Euclidean errors for both rounded outputs. -/
def ButterflyCheck (a b w x y : ComplexRat) (mag rounding : ℚ) : Prop :=
  0 ≤ mag ∧ b.squareNorm ≤ mag^2 ∧ 0 ≤ rounding ∧
  ((a.add (w.mul b)).sub x).squareNorm ≤ rounding^2 ∧
  ((a.sub (w.mul b)).sub y).squareNorm ≤ rounding^2

instance (a b w x y : ComplexRat) (mag rounding : ℚ) :
    Decidable (ButterflyCheck a b w x y mag rounding) := by
  unfold ButterflyCheck
  infer_instance

/-- A checked rational butterfly propagates the enclosure of the exact complex transform. -/
theorem checkedButterfly {a b w : ℂ} (A B W X Y : ComplexRat) {mag rounding : ℚ}
    (guards : ButterflyCheck A B W X Y mag rounding) {ea eb ew : ℝ}
    (hw : ‖w‖ = 1) (ha : ‖a-A.toComplex‖ ≤ ea) (hb : ‖b-B.toComplex‖ ≤ eb)
    (hW : ‖w-W.toComplex‖ ≤ ew) :
    ‖(a+w*b)-X.toComplex‖ ≤ ea+eb+ew*(mag : ℝ)+(rounding : ℝ) ∧
    ‖(a-w*b)-Y.toComplex‖ ≤ ea+eb+ew*(mag : ℝ)+(rounding : ℝ) := by
  obtain ⟨hmag, hB, hround, hx, hy⟩ := guards
  have hnormB := ComplexRat.norm_le hmag hB
  have hx' := ComplexRat.norm_le hround hx
  have hy' := ComplexRat.norm_le hround hy
  simp only [ComplexRat.toComplex_add, ComplexRat.toComplex_sub, ComplexRat.toComplex_mul] at hx' hy'
  obtain ⟨h₁, h₂⟩ := butterfly_error hw ha hb hW hx' hy'
  have hprod := mul_le_mul_of_nonneg_left hnormB ((norm_nonneg _).trans hW)
  constructor <;> linarith only [h₁, h₂, hprod]

#print axioms bucketTaylor_error
#print axioms sineSum_le_of_bucketTaylor
#print axioms regroupMoments
#print axioms bucketTaylor_eq_moments
#print axioms butterfly_error
#print axioms radixDFT_butterfly
#print axioms unitPhase_half_period
#print axioms checkedButterfly

end MertensKernel.Phase
