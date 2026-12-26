import TiltedAmplitude

namespace MertensFullGrid.TiltedKernel

open Complex

theorem high_amplitude_polynomial {g : ℝ} (hl : 1100000 ≤ g) (hu : g ≤ 1200000) :
    ‖pairedValue 0.00000486 0 g - amplitudePolynomial 0.00000486 g 32‖ ≤ 1e-16 := by
  let z := linePoint g
  let a := ((0.00000486 : ℝ) : ℂ)*z
  have hg : 0 ≤ g := by linarith
  have hzi : z.im = g := by simp [z, linePoint, Complex.mul_im]
  have hz : (1000000 : ℝ) ≤ ‖z‖ := by
    refine (show (1000000 : ℝ) ≤ |z.im| from ?_).trans (Complex.abs_im_le_norm _)
    rw [hzi, abs_of_nonneg (by linarith)]
    linarith
  have hai : a.im = 0.00000486*g := by simp [a, Complex.mul_im, hzi]
  have har : a.re = 0.00000243 := by
    norm_num [a, z, linePoint, Complex.mul_re]
  have hal : (5 : ℝ) ≤ ‖a‖ := by
    refine (show (5 : ℝ) ≤ |a.im| from ?_).trans (Complex.abs_im_le_norm _)
    rw [hai, abs_of_nonneg (by positivity)]
    linarith
  have ha : ‖a‖ ≤ 6 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [har, hai, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
    linarith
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
  have he := amplitude_polynomial_error 0.00000486 g 32
      (R := 6) (by norm_num) (by norm_num) (by norm_num) ha
  refine he.trans (le_trans (mul_le_mul_of_nonneg_right hp ?_) ?_) <;> norm_num [Nat.factorial]

theorem high_amplitude_near {g c : ℝ} (hg : 1100000 ≤ g)
    (hl : 1100000 ≤ c) (hu : c ≤ 1200000) (hd : |g-c| ≤ 0.000011) :
    ‖pairedValue 0.00000486 0 g - amplitudePolynomial 0.00000486 c 32‖ ≤ 3e-16 := by
  have hs := pairedValue_drift (width := 0.00000486) (m := 1000000)
    (by norm_num) (by norm_num)
    ((show (1000000 : ℝ) ≤ g by linarith).trans (le_abs_self g))
    ((show (1000000 : ℝ) ≤ c by linarith).trans (le_abs_self c)) 0
  have hr : ‖pairedValue 0.00000486 0 g - pairedValue 0.00000486 0 c‖ ≤ 2e-16 := by
    refine hs.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)) (by norm_num)).trans ?_)
    norm_num
  have hh := norm_add_le
    (pairedValue 0.00000486 0 g - pairedValue 0.00000486 0 c)
    (pairedValue 0.00000486 0 c - amplitudePolynomial 0.00000486 c 32)
  rw [sub_add_sub_cancel] at hh
  exact hh.trans ((add_le_add hr (high_amplitude_polynomial hl hu)).trans (by norm_num))

#print axioms high_amplitude_near

end MertensFullGrid.TiltedKernel
