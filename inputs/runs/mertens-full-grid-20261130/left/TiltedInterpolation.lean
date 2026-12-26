import GridInterpolation

namespace MertensFullGrid.TiltedKernel

open Complex
open scoped BigOperators

noncomputable def signedWave {ι : Type*} [Fintype ι] (a : ι → ℂ) (g : ι → ℝ) (u : ℝ) : ℝ :=
  ∑ i, (a i * Complex.exp (((g i*u : ℝ) : ℂ)*I)).re

private theorem wave_re (a : ℂ) (x : ℝ) :
    (a * Complex.exp ((x : ℂ)*I)).re = a.re*Real.cos x - a.im*Real.sin x := by
  simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Uniform upper interpolation for any finite set of complex spectral
coefficients. Its curvature budget keeps the actual modulus of each
coefficient, including damping, instead of bounding sine and cosine separately. -/
theorem interpolate_signed_wave {ι : Type*} [Fintype ι] (a : ι → ℂ) (g : ι → ℝ)
    {l u r M : ℝ} (hM : (∑ i, (g i)^2 * ‖a i‖) ≤ M)
    (hlu : l ≤ u) (hur : u ≤ r) :
    signedWave a g u ≤ max (signedWave a g l) (signedWave a g r) + M*(r-l)^2/8 := by
  let f' (x : ℝ) := ∑ i, (-(a i).re*g i*Real.sin (g i*x) - (a i).im*g i*Real.cos (g i*x))
  let f'' (x : ℝ) := ∑ i, -((g i)^2)*(a i * Complex.exp (((g i*x : ℝ) : ℂ)*I)).re
  have h₁ (x : ℝ) : HasDerivAt (signedWave a g) (f' x) x := by
    unfold signedWave f'
    simp_rw [wave_re]
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    have h := (hasDerivAt_id x).const_mul (g i)
    refine (((h.cos.const_mul (a i).re).sub (h.sin.const_mul (a i).im))).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have h₂ (x : ℝ) : HasDerivAt f' (f'' x) x := by
    unfold f' f''
    simp_rw [wave_re]
    refine HasDerivAt.fun_sum (fun i _ => ?_)
    have h := (hasDerivAt_id x).const_mul (g i)
    refine (((h.sin.const_mul (-(a i).re*g i)).sub (h.cos.const_mul ((a i).im*g i)))).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  refine interpolate_upper h₁ h₂ ((Finset.sum_nonneg (fun i _ => by positivity)).trans hM)
    (fun x => ?_) hlu hur
  refine (neg_le_neg hM).trans ?_
  unfold f''
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have hh : (a i * Complex.exp (((g i*x : ℝ) : ℂ)*I)).re ≤ ‖a i‖ := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_exp]
    simp
  simpa only [neg_mul] using mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr (sq_nonneg (g i)))

#print axioms interpolate_signed_wave

end MertensFullGrid.TiltedKernel
