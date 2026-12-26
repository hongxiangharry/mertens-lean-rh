import TiltedAmplitude

namespace MertensFullGrid.TiltedKernel

open Complex

/-- Polynomial enclosure at the exact midpoint of certified bracket 2000001. -/
theorem amplitude_2000001 :
    ‖pairedValue 0.00000486 0 1131944.928761575 -
      amplitudePolynomial 0.00000486 1131944.928761575 32‖ ≤ 1e-16 := by
  let z := linePoint 1131944.928761575
  let a := ((0.00000486 : ℝ) : ℂ)*z
  have hz : (1000000 : ℝ) ≤ ‖z‖ := by
    refine (show (1000000 : ℝ) ≤ |z.im| by norm_num [z, linePoint, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.add_im]).trans
      (Complex.abs_im_le_norm _)
  have hal : (5 : ℝ) ≤ ‖a‖ := by
    refine (show (5 : ℝ) ≤ |a.im| by norm_num [a, z, linePoint, Complex.mul_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.add_im]).trans
      (Complex.abs_im_le_norm _)
  have ha : ‖a‖ ≤ 6 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    norm_num [a, z, linePoint, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
  have hn : ‖(2 : ℂ)*a+6‖ ≤ 18 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    norm_num [Complex.norm_ofNat]
    linarith only [ha]
  have hp : ‖(24 : ℂ)*(2*a+6)/(a^4*z)‖ ≤ (24:ℝ)*18/(5^4*1000000) := by
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
    have hnum : 24 * ‖(2 : ℂ)*a+6‖ ≤ (24 : ℝ)*18 :=
      mul_le_mul_of_nonneg_left hn (by norm_num)
    have hden : (5 : ℝ)^4 * 1000000 ≤ ‖a‖^4 * ‖z‖ :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hal 4) hz (by positivity) (by positivity)
    exact div_le_div₀ (by positivity : 0 ≤ (24 : ℝ)*18) hnum (by norm_num) hden
  have he := amplitude_polynomial_error 0.00000486 1131944.928761575 32
      (R := 6) (by norm_num) (by norm_num) (by norm_num) ha
  refine he.trans (le_trans (mul_le_mul_of_nonneg_right hp ?_) ?_) <;> norm_num [Nat.factorial]

#print axioms amplitude_2000001

theorem amplitude_2000001_interval {g : ℝ}
    (hl : 1131944.92876093 ≤ g) (hu : g ≤ 1131944.92876222) :
    ‖pairedValue 0.00000486 0 g -
      amplitudePolynomial 0.00000486 1131944.928761575 32‖ ≤ 1.1e-16 := by
  have hd : |g - 1131944.928761575| ≤ 0.000000645 :=
    abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩
  have hg : (1000000 : ℝ) ≤ |g| :=
    (show (1000000 : ℝ) ≤ g by linarith only [hl]).trans (le_abs_self _)
  have hs := pairedValue_drift (width := 0.00000486) (m := 1000000)
    (by norm_num) (by norm_num) hg (by norm_num : (1000000 : ℝ) ≤ |1131944.928761575|) 0
  have hr : ‖pairedValue 0.00000486 0 g - pairedValue 0.00000486 0 1131944.928761575‖ ≤
      1e-17 := by
    refine hs.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)).trans ?_)
    norm_num
  have hh := norm_add_le
    (pairedValue 0.00000486 0 g - pairedValue 0.00000486 0 1131944.928761575)
    (pairedValue 0.00000486 0 1131944.928761575 -
      amplitudePolynomial 0.00000486 1131944.928761575 32)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans ((add_le_add hr amplitude_2000001).trans (by norm_num))

#print axioms amplitude_2000001_interval

end MertensFullGrid.TiltedKernel
