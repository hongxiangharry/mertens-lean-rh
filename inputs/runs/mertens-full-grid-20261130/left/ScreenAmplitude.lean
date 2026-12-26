import TiltedAmplitude
import MertensZeroReplay

namespace MertensFullGrid.TiltedKernel

open Complex MertensZeroReplay

/-- A rational approximation valid across the whole screened spectrum. The
factor `‖a‖^4` cancels against four powers in the Taylor tail. -/
theorem screen_amplitude_polynomial {g : ℝ} (hl : 10 ≤ g) (hu : g ≤ 1200000) :
    ‖pairedValue 0.00000486 0 g - amplitudePolynomial 0.00000486 g 40‖ ≤ 1e-17 := by
  let width : ℝ := 0.00000486
  let z := linePoint g
  let a := (width : ℂ) * z
  let A := ‖a‖
  let Z := ‖z‖
  have hzi : z.im = g := by simp [z, linePoint, Complex.mul_im]
  have hZ : 10 ≤ Z := by
    change 10 ≤ ‖z‖
    exact (hl.trans (by rw [hzi, abs_of_nonneg (by linarith)])).trans
      (Complex.abs_im_le_norm z)
  have hZpos : 0 < Z := by linarith
  have hApos : 0 < A := by
    unfold A a
    rw [norm_mul]
    exact mul_pos (by norm_num [width]) hZpos
  have hai : a.im = width*g := by simp [a, Complex.mul_im, hzi]
  have har : a.re = width/2 := by norm_num [a, z, linePoint, Complex.mul_re]
  have hA : A ≤ 6 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [har, hai, abs_of_nonneg (by norm_num [width]), abs_of_nonneg (by positivity)]
    norm_num [width]
    linarith only [hu]
  have hnum : ‖(2 : ℂ)*a+6‖ ≤ 18 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    norm_num [Complex.norm_ofNat]
    change 2*A+6 ≤ 18
    linarith
  have he := amplitude_polynomial_error width g 40
    (R := A) (by norm_num [width]) hApos.le (by norm_num; linarith) (le_refl A)
  dsimp only at he
  rw [show (((40 : ℕ) : ℝ) + 1) = 41 by norm_num] at he
  change ‖pairedValue width 0 g - amplitudePolynomial width g 40‖ ≤
    ‖(24 : ℂ)*(2*a+6)/(a^4*z)‖ * ((A^40/(Nat.factorial 40 : ℝ))/(1-A/41)) at he
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat] at he
  change ‖pairedValue width 0 g - amplitudePolynomial width g 40‖ ≤
    (24 * ‖(2 : ℂ)*a+6‖ / (A^4*Z)) * ((A^40/(Nat.factorial 40 : ℝ))/(1-A/41)) at he
  have heq : (24 * ‖(2 : ℂ)*a+6‖ / (A^4*Z)) * ((A^40/(Nat.factorial 40 : ℝ))/(1-A/41)) =
      (24 * ‖(2 : ℂ)*a+6‖ * A^36) / (Z*(Nat.factorial 40 : ℝ)*(1-A/41)) := by
    have hq : 0 < 1-A/41 := by linarith
    have hp : A^40 = A^4*A^36 := by rw [← pow_add]
    rw [hp]
    field_simp [hApos.ne', hZpos.ne', hq.ne']
  rw [heq] at he
  calc
    _ ≤ (24 * ‖(2 : ℂ)*a+6‖ * A^36) / (Z*(Nat.factorial 40 : ℝ)*(1-A/41)) := he
    _ ≤ (24*18*6^36 : ℝ) / (10*(Nat.factorial 40 : ℝ)*(1-6/41)) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left hnum (by norm_num))
          (pow_le_pow_left₀ hApos.le hA _) (by positivity) (by positivity)
      · positivity
      · gcongr
    _ ≤ _ := by norm_num [Nat.factorial]

noncomputable def bracketAmplitudeRadius (r : Bracket) : ℝ :=
  (r.upper-r.lower)*(2*((2/5)*0.00000486)/r.lower + 1/r.lower^2) + 1e-17

theorem screen_amplitude_for_bracket {r : Bracket} {g : ℝ}
    (hl : 10 ≤ r.lower) (hu : r.upper ≤ 1200000) (hg : g ∈ Set.Ioo r.lower r.upper) :
    ‖pairedValue 0.00000486 0 g -
      amplitudePolynomial 0.00000486 ((r.lower+r.upper)/2) 40‖ ≤
      bracketAmplitudeRadius r := by
  let c := (r.lower+r.upper)/2
  have hc : r.lower ≤ c := by dsimp [c]; linarith only [hg.1, hg.2]
  have hcu : c ≤ 1200000 := by dsimp [c]; linarith only [hu, hg.1, hg.2]
  have hd : 2*|g-c| ≤ r.upper-r.lower := by
    rw [mul_comm]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp
    apply abs_le.mpr
    dsimp [c]
    constructor <;> linarith only [hg.1, hg.2]
  have hp : 0 < r.lower := by linarith only [hl]
  have h := pairedValue_drift (width := 0.00000486) (by norm_num) hp
    (hg.1.le.trans (le_abs_self _)) (hc.trans (le_abs_self _)) 0
  rw [abs_zero, zero_add] at h
  have hlocal := h.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  have hpoly := screen_amplitude_polynomial (hl.trans hc) hcu
  calc
    _ ≤ ‖pairedValue 0.00000486 0 g-pairedValue 0.00000486 0 c‖ +
          ‖pairedValue 0.00000486 0 c-amplitudePolynomial 0.00000486 c 40‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hlocal hpoly

theorem screen_amplitude_from_certified {rows : List Bracket} (C : Certificate rows)
    (i : Fin rows.length) (hl : 10 ≤ rows[i].lower) (hu : rows[i].upper ≤ 1200000) :
    ‖pairedValue 0.00000486 0 (C.ordinate i) -
      amplitudePolynomial 0.00000486 ((rows[i].lower+rows[i].upper)/2) 40‖ ≤
      bracketAmplitudeRadius rows[i] :=
  screen_amplitude_for_bracket hl hu (C.ordinate_mem i)

#print axioms screen_amplitude_polynomial
#print axioms screen_amplitude_from_certified

end MertensFullGrid.TiltedKernel
