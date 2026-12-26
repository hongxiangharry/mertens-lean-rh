module
public import LeftCoeffBasics
public import FastFFT
public import TiltedGridDFT
public import TiltedAmplitude
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section

namespace MertensFullGrid.LeftCoeff

open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel
open scoped BigOperators

set_option maxHeartbeats 4000000

noncomputable def value (z : Pair) : ℂ := Fixed.value scale ⟨z.1, z.2⟩
noncomputable def ampValue (z : Pair) : ℂ := Fixed.value ampScale ⟨z.1, z.2⟩

noncomputable def gamma (w : ℕ) : ℝ := (gammaCode w : ℝ) / (denominator : ℝ)
noncomputable def residual (w : ℕ) : ℝ := (residualNum w : ℝ) / (scale : ℝ)
noncomputable def reduced (originNum centerNum : Int) (w : ℕ) : ℝ :=
  (phaseNum originNum centerNum w : ℝ) / (scale : ℝ)

private theorem scale_pos : (0 : ℝ) < scale := by norm_num [scale]
private theorem scale_ne : (scale : ℝ) ≠ 0 := scale_pos.ne'
private theorem ampScale_pos : (0 : ℝ) < ampScale := by norm_num [ampScale]
private theorem ampScale_ne : (ampScale : ℝ) ≠ 0 := ampScale_pos.ne'

@[simp] theorem add_value (a b : Pair) : value (add a b) = value a + value b := by
  apply Complex.ext <;> simp [value, Fixed.value, add, add_div]

@[simp] theorem zero_value : value (0, 0) = 0 := by
  apply Complex.ext <;> simp [value, Fixed.value]

private theorem add_ampValue (a b : Pair) : ampValue (add a b) = ampValue a + ampValue b := by
  apply Complex.ext <;> simp [ampValue, Fixed.value, add, add_div]

private theorem positive_factorial (j : ℕ) : factorial j = Nat.factorial j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [factorial, Nat.factorial_succ, ih]

private theorem intDiv_error (a : ℤ) (b : ℕ) (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ) - ((a / (b : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hbi : (0 : ℤ) < b := by exact_mod_cast hb
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have hc : ((a % (b : ℤ) : ℤ) : ℝ) + (b : ℝ) * ((a / (b : ℤ) : ℤ) : ℝ) = a := by
    exact_mod_cast Int.emod_add_mul_ediv a (b : ℤ)
  have hmod₀ : (0 : ℝ) ≤ ((a % (b : ℤ) : ℤ) : ℝ) := by
    exact_mod_cast Int.emod_nonneg a hbi.ne'
  have hmod₁ : ((a % (b : ℤ) : ℤ) : ℝ) ≤ b := by
    exact_mod_cast (Int.emod_lt_of_pos a hbi).le
  have hr : (a : ℝ) / (b : ℝ) - ((a / (b : ℤ) : ℤ) : ℝ) =
      ((a % (b : ℤ) : ℤ) : ℝ) / (b : ℝ) := by
    apply (eq_div_iff hbr.ne').2
    field_simp
    linarith only [hc]
  rw [hr, abs_of_nonneg (div_nonneg hmod₀ hbr.le), div_le_one hbr]
  exact hmod₁

private theorem intDiv_scaled (a : ℤ) (b : ℕ) (hb : 0 < b) :
    |(a : ℝ) / (b : ℝ) / (scale : ℝ) - ((a / (b : ℤ) : ℤ) : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
  rw [← sub_div, abs_div, abs_of_pos scale_pos]
  exact div_le_div_of_nonneg_right (intDiv_error a b hb) scale_pos.le

private theorem i_pow_four : I^4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
  norm_num

theorem rotate_value (n : ℕ) (z : Pair) : value (rotate n z) = value z * I^n := by
  have hpow : I^n = I^(n % 4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4]
    rw [pow_add, pow_mul, i_pow_four, one_pow, mul_one]
  rw [hpow]
  unfold rotate
  generalize h : n % 4 = j
  have hj : j < 4 := h ▸ Nat.mod_lt n (by decide)
  interval_cases j
  · simp
  · apply Complex.ext <;> simp [value, Fixed.value, Complex.mul_re, Complex.mul_im, neg_div]
  · rw [Complex.I_sq, mul_neg, mul_one]
    apply Complex.ext <;> simp [value, Fixed.value, neg_div]
  · rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq]
    apply Complex.ext <;> simp [value, Fixed.value, Complex.mul_re, Complex.mul_im, neg_div]

private theorem phase_quarter (n : ℕ) : unitPhase ((n : ℝ) * Real.pi / 2) = I^n := by
  rw [mul_div_assoc]
  unfold unitPhase
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

private theorem pi_bounds :
    |(2 * Real.pi : ℝ) - (twoPiNum : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) ∧
    |(Real.pi / 2 : ℝ) - (halfPiNum : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
  have hlo := Real.pi_gt_d20
  have hhi := Real.pi_lt_d20
  constructor <;> rw [abs_le] <;> constructor <;> norm_num [twoPiNum, halfPiNum, scale] at * <;> linarith

private theorem poly_identity (a : ℂ) (n : ℕ) :
    a^2 - 4*a + 6 - (2*a + 6) * ∑ k ∈ Finset.range (n + 4), (-a)^k / (Nat.factorial k : ℂ) =
      a^4 * (∑ m ∈ Finset.range n,
        (-1 : ℂ)^m * ((2*m + 2 : ℂ) / (Nat.factorial (m + 4) : ℂ)) * a^m) +
      2 * (-a)^(n + 4) / (Nat.factorial (n + 3) : ℂ) := by
  induction n with
  | zero =>
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ← sub_sub, ih, Finset.sum_range_succ, mul_add]
    have hf : (Nat.factorial (n + 4) : ℂ) = ((n + 4 : ℕ) : ℂ) * (Nat.factorial (n + 3) : ℂ) := by
      exact_mod_cast Nat.factorial_succ (n + 3)
    have hne : (Nat.factorial (n + 3) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + 3)).ne'
    have hn4 : ((n + 4 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_pos (n + 3)).ne'
    have hne4 : (Nat.factorial (n + 4) : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (n + 4)).ne'
    have ha4 : (-a)^(n + 4) = (-1 : ℂ)^n * a^4 * a^n := by
      rw [neg_pow, show n + 4 = 4 + n by omega, pow_add, pow_add]
      have h1 : (-1 : ℂ)^4 = 1 := by norm_num
      rw [mul_assoc ((-1 : ℂ)^4), h1, one_mul]
      ring
    have ha5 : (-a)^(n + 5) = (-1 : ℂ)^(n + 1) * a^4 * a^(n + 1) := by
      rw [neg_pow, show n + 5 = 4 + (n + 1) by omega, pow_add, pow_add]
      have h1 : (-1 : ℂ)^4 = 1 := by norm_num
      rw [mul_assoc ((-1 : ℂ)^4), h1, one_mul]
      ring
    rw [show n + 1 + 4 = n + 5 by omega, show n + 1 + 3 = n + 4 by omega]
    rw [hf, ha4, ha5]
    generalize (∑ m ∈ Finset.range n, (-1 : ℂ)^m * ((2*m + 2 : ℂ) / (Nat.factorial (m + 4) : ℂ)) * a^m) = S
    field_simp [hne, hne4, hn4]
    push_cast
    ring

theorem amplitudePolynomial_eq_series (width g : ℝ) (hw : width ≠ 0) (hg : g ≠ 0) :
    let z := linePoint g
    let a := (width : ℂ) * z
    amplitudePolynomial width g 40 =
      ((∑ m ∈ Finset.range 36,
        (-1 : ℂ)^m * (24 * (2*m + 2 : ℂ) / (Nat.factorial (m + 4) : ℂ)) * a^m) +
        48 * (-a)^36 / (Nat.factorial 39 : ℂ)) / z := by
  dsimp only
  let z := linePoint g
  let a := (width : ℂ) * z
  have hz : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [z, linePoint, Complex.mul_re] at this
  have ha : a ≠ 0 := mul_ne_zero (by simpa using hw) hz
  have hid := poly_identity a 36
  have ha40 : (-a)^40 = a^4 * (-a)^36 := by
    rw [neg_pow, neg_pow, show (40 : ℕ) = 4 + 36 by decide, pow_add]
    have h1 : (-1 : ℂ)^4 = 1 := by norm_num
    rw [mul_assoc ((-1 : ℂ)^4), h1, one_mul]
    ring
  have ha40' : a^40 = a^4 * a^36 := by ring
  unfold amplitudePolynomial
  dsimp [z, a] at hid ⊢
  rw [← pow_two ((width : ℂ) * linePoint g), show (40 : ℕ) = 36 + 4 by decide, hid, neg_pow]
  have h1 : (-1 : ℂ)^40 = 1 := by norm_num
  have h1' : (-1 : ℂ)^36 = 1 := by norm_num
  rw [neg_pow ((width : ℂ) * linePoint g) 36, h1, h1', one_mul, one_mul, ha40']
  have hsum : (∑ m ∈ Finset.range 36, (-1 : ℂ)^m * (24 * (2*m + 2 : ℂ) / (Nat.factorial (m + 4) : ℂ)) * a^m) =
      24 * (∑ m ∈ Finset.range 36, (-1 : ℂ)^m * ((2*m + 2 : ℂ) / (Nat.factorial (m + 4) : ℂ)) * a^m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsum]
  generalize (∑ m ∈ Finset.range 36, (-1 : ℂ)^m * ((2*m + 2 : ℂ) / (Nat.factorial (m + 4) : ℂ)) * a^m) = S
  have hw' : (width : ℂ) ≠ 0 := by simpa using hw
  dsimp [a, z] at *
  field_simp [hz, hw']
  ring

private theorem cmul_ampScale_error (A B : Pair) :
    ‖ampValue (ampCMul A B) - ampValue A * ampValue B‖ ≤ 2 / (ampScale : ℝ) := by
  have hnat : (0 : ℕ) < ampScale := by decide
  let xr : ℝ := ((A.1 : ℝ) * (B.1 : ℝ) - (A.2 : ℝ) * (B.2 : ℝ)) / (ampScale : ℝ) / (ampScale : ℝ)
  let xi : ℝ := ((A.1 : ℝ) * (B.2 : ℝ) + (A.2 : ℝ) * (B.1 : ℝ)) / (ampScale : ℝ) / (ampScale : ℝ)
  have hX : ampValue A * ampValue B = (xr : ℂ) + (xi : ℂ) * I := by
    apply Complex.ext
    · simp only [ampValue, Fixed.value, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one,
        sub_zero, add_zero, xr]; ring
    · simp only [ampValue, Fixed.value, Complex.mul_im, Complex.add_im, Complex.ofReal_im,
        Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one,
        add_zero, zero_add, xi]; ring
  rw [hX]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hr : |(↑((A.1 * B.1 - A.2 * B.2) / (ampScale : ℤ)) / (ampScale : ℝ)) - xr| ≤ 1 / (ampScale : ℝ) := by
    rw [abs_sub_comm]
    have he : xr = (((A.1 * B.1 - A.2 * B.2 : ℤ) : ℝ) / (ampScale : ℝ)) / (ampScale : ℝ) := by
      dsimp [xr]; push_cast; rfl
    rw [he, ← sub_div, abs_div, abs_of_pos ampScale_pos]
    exact div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using intDiv_error (A.1 * B.1 - A.2 * B.2) ampScale hnat) ampScale_pos.le
  have hi : |(↑((A.1 * B.2 + A.2 * B.1) / (ampScale : ℤ)) / (ampScale : ℝ)) - xi| ≤ 1 / (ampScale : ℝ) := by
    rw [abs_sub_comm]
    have he : xi = (((A.1 * B.2 + A.2 * B.1 : ℤ) : ℝ) / (ampScale : ℝ)) / (ampScale : ℝ) := by
      dsimp [xi]; push_cast; rfl
    rw [he, ← sub_div, abs_div, abs_of_pos ampScale_pos]
    exact div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using intDiv_error (A.1 * B.2 + A.2 * B.1) ampScale hnat) ampScale_pos.le
  simp only [ampValue, ampCMul, Fixed.value, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hr hi ⊢
  linarith only [hr, hi]

private theorem ampScale_nat_pos : (0 : ℕ) < ampScale := by decide

private theorem cdiv_ampScale_error (A B : Pair) {z : ℂ}
    (hz : 10 ≤ ‖z‖) (hB : ‖ampValue B - z‖ ≤ 2 / (ampScale : ℝ))
    {s : ℂ} (hs : ‖s‖ ≤ 100) (hA : ‖ampValue A - s‖ ≤ 3 / 10^10) :
    ‖ampValue (ampCDiv A B) - s / z‖ ≤ 4 / 10^11 := by
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
  have hB_norm : 9 ≤ ‖ampValue B‖ := by
    have := norm_sub_norm_le z (ampValue B)
    rw [norm_sub_rev] at this
    have h2 : (2 : ℝ) / (ampScale : ℝ) ≤ 1 := by norm_num [ampScale]
    linarith only [hz, hB, this, h2]
  have hB_ne : ampValue B ≠ 0 := by intro h; rw [h, norm_zero] at hB_norm; linarith
  let d : ℤ := B.1 * B.1 + B.2 * B.2
  have hd_pos : 0 < d := by
    have hnormSq : ‖ampValue B‖^2 = (d : ℝ) / (ampScale : ℝ)^2 := by
      rw [Complex.sq_norm]
      simp only [ampValue, Fixed.value, Complex.normSq_apply, d]
      push_cast
      ring
    have hposR : (0 : ℝ) < (d : ℝ) := by
      have : (0 : ℝ) < ‖ampValue B‖^2 := by positivity
      rw [hnormSq] at this
      exact (div_pos_iff_of_pos_right (by positivity)).mp this
    exact_mod_cast hposR
  have hd_nat : 0 < d.natAbs := Int.natAbs_pos.mpr hd_pos.ne'
  have hd_eq : (d : ℤ) = (d.natAbs : ℤ) := (Int.natAbs_of_nonneg hd_pos.le).symm
  let xr : ℝ := ((A.1 : ℝ) * (B.1 : ℝ) + (A.2 : ℝ) * (B.2 : ℝ)) * (ampScale : ℝ) / (d : ℝ) / (ampScale : ℝ)
  let xi : ℝ := ((A.2 : ℝ) * (B.1 : ℝ) - (A.1 : ℝ) * (B.2 : ℝ)) * (ampScale : ℝ) / (d : ℝ) / (ampScale : ℝ)
  have hdiv_exact : ampValue A / ampValue B = (xr : ℂ) + (xi : ℂ) * I := by
    let yr : ℝ := ((A.1 : ℝ) * (B.1 : ℝ) + (A.2 : ℝ) * (B.2 : ℝ)) / (ampScale : ℝ)^2
    let yi : ℝ := ((A.2 : ℝ) * (B.1 : ℝ) - (A.1 : ℝ) * (B.2 : ℝ)) / (ampScale : ℝ)^2
    have hmul : ampValue A * starRingEnd ℂ (ampValue B) = (yr : ℂ) + (yi : ℂ) * I := by
      apply Complex.ext
      · simp only [ampValue, Fixed.value, yr, Complex.mul_re, Complex.conj_re, Complex.conj_im,
          Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, sub_zero, add_zero]
        ring
      · simp only [ampValue, Fixed.value, yi, Complex.mul_im, Complex.conj_re, Complex.conj_im,
          Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, zero_add]
        ring
    have hns : (Complex.normSq (ampValue B) : ℂ) = (((d : ℝ) / (ampScale : ℝ)^2 : ℝ) : ℂ) := by
      have : Complex.normSq (ampValue B) = (d : ℝ) / (ampScale : ℝ)^2 := by
        simp [ampValue, Fixed.value, Complex.normSq_apply, d]; ring
      exact_mod_cast this
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, hmul, Complex.ofReal_inv, hns, ← Complex.ofReal_inv]
    apply Complex.ext
    · simp only [xr, yr, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      field_simp [ampScale_ne, show (d : ℝ) ≠ 0 by exact_mod_cast hd_pos.ne']
    · simp only [xi, yi, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      field_simp [ampScale_ne, show (d : ℝ) ≠ 0 by exact_mod_cast hd_pos.ne']
  have hround : ‖ampValue (ampCDiv A B) - ampValue A / ampValue B‖ ≤ 2 / (ampScale : ℝ) := by
    rw [hdiv_exact]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hd_cast : (d.natAbs : ℝ) = (d : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) hd_eq.symm
    have hr : |(↑(((A.1 * B.1 + A.2 * B.2) * (ampScale : ℤ)) / d) / (ampScale : ℝ)) - xr| ≤ 1 / (ampScale : ℝ) := by
      rw [abs_sub_comm]
      have he : xr = (((A.1 * B.1 + A.2 * B.2) * (ampScale : ℤ) : ℤ) : ℝ) / (d.natAbs : ℝ) / (ampScale : ℝ) := by
        dsimp [xr]; rw [hd_cast]; push_cast; field_simp [ampScale_ne, show (d : ℝ) ≠ 0 by exact_mod_cast hd_pos.ne']; norm_num [ampScale]
      rw [he, ← sub_div, abs_div, abs_of_pos ampScale_pos]
      have hid := intDiv_error ((A.1 * B.1 + A.2 * B.2) * (ampScale : ℤ)) d.natAbs hd_nat
      rw [← hd_eq] at hid
      simpa [abs_sub_comm] using div_le_div_of_nonneg_right hid ampScale_pos.le
    have hi : |(↑(((A.2 * B.1 - A.1 * B.2) * (ampScale : ℤ)) / d) / (ampScale : ℝ)) - xi| ≤ 1 / (ampScale : ℝ) := by
      rw [abs_sub_comm]
      have he : xi = (((A.2 * B.1 - A.1 * B.2) * (ampScale : ℤ) : ℤ) : ℝ) / (d.natAbs : ℝ) / (ampScale : ℝ) := by
        dsimp [xi]; rw [hd_cast]; push_cast; field_simp [ampScale_ne, show (d : ℝ) ≠ 0 by exact_mod_cast hd_pos.ne']; norm_num [ampScale]
      rw [he, ← sub_div, abs_div, abs_of_pos ampScale_pos]
      have hid := intDiv_error ((A.2 * B.1 - A.1 * B.2) * (ampScale : ℤ)) d.natAbs hd_nat
      rw [← hd_eq] at hid
      simpa [abs_sub_comm] using div_le_div_of_nonneg_right hid ampScale_pos.le
    simp only [ampValue, ampCDiv, Fixed.value, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hr hi ⊢
    linarith only [hr, hi]
  have hdiff : ampValue A / ampValue B - s / z =
      (ampValue A - s) / ampValue B + s * (z - ampValue B) / (ampValue B * z) := by
    field_simp [hB_ne, hz_ne]
    ring
  have h2 : ‖ampValue A / ampValue B - s / z‖ ≤ (3 / 10^10) / 9 + 100 * (2 / (ampScale : ℝ)) / 90 := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, norm_div, norm_mul, norm_mul]
    have h1 : ‖ampValue A - s‖ / ‖ampValue B‖ ≤ (3 / 10^10) / 9 :=
      div_le_div₀ (by positivity) hA (by positivity) hB_norm
    have h2' : ‖s‖ * ‖z - ampValue B‖ / (‖ampValue B‖ * ‖z‖) ≤ 100 * (2 / (ampScale : ℝ)) / 90 := by
      rw [norm_sub_rev z (ampValue B)]
      exact div_le_div₀ (by positivity) (mul_le_mul hs hB (norm_nonneg _) (by positivity))
        (by positivity) (by nlinarith only [hB_norm, hz])
    exact add_le_add h1 h2'
  have hcomb := (norm_add_le (ampValue (ampCDiv A B) - ampValue A / ampValue B) (ampValue A / ampValue B - s / z))
  rw [sub_add_sub_cancel] at hcomb
  refine hcomb.trans ((add_le_add hround h2).trans ?_)
  norm_num [ampScale]

private theorem ampScale_div_2_pow_68 (q : Pair) :
    ‖value (q.1 / (2^68 : Int), q.2 / (2^68 : Int)) - ampValue q‖ ≤ 2 / (scale : ℝ) := by
  have h1 : ((q.1 / (2^68 : ℤ) : ℤ) : ℝ) / (scale : ℝ) - (q.1 : ℝ) / (ampScale : ℝ) =
      ((q.1 / (2^68 : ℤ) : ℤ) : ℝ) / (scale : ℝ) - ((q.1 : ℝ) / (2^68 : ℝ)) / (scale : ℝ) := by
    have hs : (ampScale : ℝ) = (2^68 : ℝ) * (scale : ℝ) := by norm_num [ampScale, scale]
    rw [hs]; ring
  have h2 : ((q.2 / (2^68 : ℤ) : ℤ) : ℝ) / (scale : ℝ) - (q.2 : ℝ) / (ampScale : ℝ) =
      ((q.2 / (2^68 : ℤ) : ℤ) : ℝ) / (scale : ℝ) - ((q.2 : ℝ) / (2^68 : ℝ)) / (scale : ℝ) := by
    have hs : (ampScale : ℝ) = (2^68 : ℝ) * (scale : ℝ) := by norm_num [ampScale, scale]
    rw [hs]; ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [value, ampValue, Fixed.value, Complex.sub_re, Complex.sub_im]
  rw [h1, h2]
  have e1 := intDiv_scaled q.1 (2^68) (by decide)
  have e2 := intDiv_scaled q.2 (2^68) (by decide)
  push_cast at e1 e2 ⊢
  rw [abs_sub_comm] at e1 e2
  linarith only [e1, e2]

private theorem cmul_scale_error (A B : Pair) :
    ‖value (cmul A B) - value A * value B‖ ≤ 2 / (scale : ℝ) := by
  have hnat : (0 : ℕ) < scale := by decide
  let xr : ℝ := ((A.1 : ℝ) * (B.1 : ℝ) - (A.2 : ℝ) * (B.2 : ℝ)) / (scale : ℝ) / (scale : ℝ)
  let xi : ℝ := ((A.1 : ℝ) * (B.2 : ℝ) + (A.2 : ℝ) * (B.1 : ℝ)) / (scale : ℝ) / (scale : ℝ)
  have hX : value A * value B = (xr : ℂ) + (xi : ℂ) * I := by
    apply Complex.ext
    · simp only [value, Fixed.value, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, xr]; ring
    · simp only [value, Fixed.value, Complex.mul_im, Complex.add_im, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add, xi]; ring
  rw [hX]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have hr : |(↑((A.1 * B.1 - A.2 * B.2) / (scale : ℤ)) / (scale : ℝ)) - xr| ≤ 1 / (scale : ℝ) := by
    rw [abs_sub_comm]
    have he : xr = (((A.1 * B.1 - A.2 * B.2 : ℤ) : ℝ) / (scale : ℝ)) / (scale : ℝ) := by
      dsimp [xr]; push_cast; rfl
    rw [he, ← sub_div, abs_div, abs_of_pos scale_pos]
    exact div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using intDiv_error (A.1 * B.1 - A.2 * B.2) scale hnat) scale_pos.le
  have hi : |(↑((A.1 * B.2 + A.2 * B.1) / (scale : ℤ)) / (scale : ℝ)) - xi| ≤ 1 / (scale : ℝ) := by
    rw [abs_sub_comm]
    have he : xi = (((A.1 * B.2 + A.2 * B.1 : ℤ) : ℝ) / (scale : ℝ)) / (scale : ℝ) := by
      dsimp [xi]; push_cast; rfl
    rw [he, ← sub_div, abs_div, abs_of_pos scale_pos]
    exact div_le_div_of_nonneg_right (by simpa [abs_sub_comm] using intDiv_error (A.1 * B.2 + A.2 * B.1) scale hnat) scale_pos.le
  simp only [value, cmul, Fixed.value, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at hr hi ⊢
  linarith only [hr, hi]

private noncomputable def ampSeries (a : ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (32 - k),
    (-1 : ℂ)^(m + k) * (24 * (2 * (m + k : ℂ) + 2) / (Nat.factorial (m + k + 4) : ℂ)) * a^m

private theorem ampSeries_step (a : ℂ) {k : ℕ} (hk : k < 32) :
    ampSeries a k =
      (-1 : ℂ)^k * (24 * (2 * (k : ℂ) + 2) / (Nat.factorial (k + 4) : ℂ)) +
      a * ampSeries a (k + 1) := by
  unfold ampSeries
  rw [show 32 - k = (32 - (k + 1)) + 1 by omega, Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.zero_add, Nat.cast_zero, zero_add, pow_zero, mul_one]
  rw [add_comm]
  have hs : ∑ x ∈ Finset.range (32 - (k + 1)),
      (-1 : ℂ)^(x + 1 + k) * (24 * (2 * ((x + 1 : ℕ) + (k : ℂ)) + 2) / (Nat.factorial (x + 1 + k + 4) : ℂ)) * a^(x + 1) =
      ∑ m ∈ Finset.range (32 - (k + 1)),
        a * ((-1 : ℂ)^(m + (k + 1)) * (24 * (2 * ((m : ℂ) + ((k + 1 : ℕ) : ℂ)) + 2) / (Nat.factorial (m + (k + 1) + 4) : ℂ)) * a^m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show m + 1 + k = m + (k + 1) by omega, pow_succ a m]
    push_cast
    ring
  rw [hs]

private theorem ampSeries_norm {a : ℂ} (ha : ‖a‖ ≤ 6) (k : ℕ) : ‖ampSeries a k‖ ≤ 60 := by
  unfold ampSeries
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m ∈ Finset.range (32 - k),
          (24 * (2 * (m + k : ℝ) + 2) / (Nat.factorial (m + k + 4) : ℝ)) * (6 : ℝ)^m := by
      refine Finset.sum_le_sum fun m _ => ?_
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      have hnonneg : 0 ≤ (24 * (2 * (m + k : ℝ) + 2) / (Nat.factorial (m + k + 4) : ℝ)) := by positivity
      have hnorm : ‖(24 * (2 * (m + k : ℂ) + 2) / (Nat.factorial (m + k + 4) : ℂ))‖ =
          24 * (2 * (m + k : ℝ) + 2) / (Nat.factorial (m + k + 4) : ℝ) := by
        have hc : (24 * (2 * (m + k : ℂ) + 2) / (Nat.factorial (m + k + 4) : ℂ)) =
            ((24 * (2 * (m + k : ℝ) + 2) / (Nat.factorial (m + k + 4) : ℝ) : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hc, Complex.norm_real, Real.norm_of_nonneg hnonneg]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha m) hnonneg
    _ ≤ ∑ m ∈ Finset.range 32,
          (48 * (m + 1 : ℝ) / (Nat.factorial (m + 4) : ℝ)) * (6 : ℝ)^m := by
      have hterm (m : ℕ) :
          (24 * (2 * (m + k : ℝ) + 2) / (Nat.factorial (m + k + 4) : ℝ)) ≤
          48 * (m + 1 : ℝ) / (Nat.factorial (m + 4) : ℝ) := by
        have h1 : 24 * (2 * (m + k : ℝ) + 2) = 48 * (m + k + 1 : ℝ) := by ring
        rw [h1]
        have hanti : ∀ n : ℕ, (n + 2 : ℝ) / (Nat.factorial (n + 5) : ℝ) ≤
            (n + 1 : ℝ) / (Nat.factorial (n + 4) : ℝ) := by
          intro n
          have hpos : (0 : ℝ) < Nat.factorial (n + 4) := by positivity
          have hf' : (Nat.factorial (n + 5) : ℝ) = ((n + 5 : ℕ) : ℝ) * (Nat.factorial (n + 4) : ℝ) := by
            exact_mod_cast Nat.factorial_succ (n + 4)
          rw [hf', div_le_div_iff₀ (by positivity) hpos]
          have h1' : (n + 2 : ℝ) ≤ (n + 1 : ℝ) * ((n + 5 : ℕ) : ℝ) := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            push_cast
            nlinarith
          have hmul := mul_le_mul_of_nonneg_right h1' hpos.le
          linarith only [hmul]
        have hgen : ∀ d : ℕ, (m + d + 1 : ℝ) / (Nat.factorial (m + d + 4) : ℝ) ≤
            (m + 1 : ℝ) / (Nat.factorial (m + 4) : ℝ) := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            refine le_trans ?_ ih
            have := hanti (m + d)
            rw [show m + (d + 1) + 4 = (m + d) + 5 by omega,
                show m + d + 4 = (m + d) + 4 by omega]
            have hnum : (m : ℝ) + ((d + 1 : ℕ) : ℝ) + 1 = ((m + d : ℕ) : ℝ) + 2 := by push_cast; ring
            have hnum2 : (m : ℝ) + (d : ℝ) + 1 = ((m + d : ℕ) : ℝ) + 1 := by push_cast; ring
            rw [hnum, hnum2]
            exact this
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left (hgen k) (by norm_num)
      refine (Finset.sum_le_sum fun m _ =>
        mul_le_mul_of_nonneg_right (hterm m) (by positivity)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (by omega : 32 - k ≤ 32)) (fun _ _ _ => by positivity)
    _ ≤ 60 := by
      -- For m >= 10, 48*(m+1)/(m+4)! * 6^m <= (1/2)^(m-10)
      have hterm_ge : ∀ m : ℕ, 10 ≤ m →
          (48 * (m + 1 : ℝ) / (Nat.factorial (m + 4) : ℝ)) * (6 : ℝ)^m ≤ (1/2 : ℝ)^(m - 10) := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have h14 : (Nat.factorial (10 + 4) : ℝ) = 87178291200 := by
            exact_mod_cast (by decide : Nat.factorial (10 + 4) = 87178291200)
          rw [h14]
          norm_num
        | succ m hm ih =>
          rw [show m + 1 - 10 = (m - 10) + 1 by omega, pow_succ, pow_succ,
            show m + 1 + 4 = (m + 4) + 1 by omega, Nat.factorial_succ]
          push_cast
          have hstep : (48 * ((m : ℝ) + 1 + 1) / ((((m : ℝ) + 4 + 1)) * (Nat.factorial (m + 4) : ℝ))) *
              ((6 : ℝ)^m * 6) ≤
              ((48 * (m + 1 : ℝ) / (Nat.factorial (m + 4) : ℝ)) * (6 : ℝ)^m) * (1/2 : ℝ) := by
            have hfac : (0 : ℝ) < Nat.factorial (m + 4) := by positivity
            have hm10 : (10 : ℝ) ≤ m := by exact_mod_cast hm
            have hle : 48 * ((m : ℝ) + 1 + 1) * 6 / ((m : ℝ) + 4 + 1) ≤
                48 * (m + 1 : ℝ) * (1/2 : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith
            calc
              _ = (48 * ((m : ℝ) + 1 + 1) * 6 / ((m : ℝ) + 4 + 1)) *
                    ((6 : ℝ)^m / (Nat.factorial (m + 4) : ℝ)) := by field_simp
              _ ≤ (48 * (m + 1 : ℝ) * (1/2 : ℝ)) * ((6 : ℝ)^m / (Nat.factorial (m + 4) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hle (by positivity)
              _ = _ := by ring
          exact hstep.trans (mul_le_mul_of_nonneg_right ih (by norm_num))
      rw [show (32 : ℕ) = 10 + 22 by decide, Finset.sum_range_add]
      have hhead : ∑ m ∈ Finset.range 10, (48 * (m + 1 : ℝ) / (Nat.factorial (m + 4) : ℝ)) * (6 : ℝ)^m ≤ 55 := by
        have hf : ∀ k : ℕ, k < 10 →
            (48 * (k + 1 : ℝ) / (Nat.factorial (k + 4) : ℝ)) * (6 : ℝ)^k ≤
              if k = 0 then 2 else if k = 1 then 5 else if k = 2 then 8 else if k = 3 then 9
              else if k = 4 then 8 else if k = 5 then 7 else if k = 6 then 5 else if k = 7 then 3
              else if k = 8 then 2 else 1 := by
          intro k hk
          interval_cases k
          · have : (Nat.factorial 4 : ℝ) = 24 := by exact_mod_cast (by decide : Nat.factorial 4 = 24)
            rw [this]; norm_num
          · have : (Nat.factorial 5 : ℝ) = 120 := by exact_mod_cast (by decide : Nat.factorial 5 = 120)
            rw [this]; norm_num
          · have : (Nat.factorial 6 : ℝ) = 720 := by exact_mod_cast (by decide : Nat.factorial 6 = 720)
            rw [this]; norm_num
          · have : (Nat.factorial 7 : ℝ) = 5040 := by exact_mod_cast (by decide : Nat.factorial 7 = 5040)
            rw [this]; norm_num
          · have : (Nat.factorial 8 : ℝ) = 40320 := by exact_mod_cast (by decide : Nat.factorial 8 = 40320)
            rw [this]; norm_num
          · have : (Nat.factorial 9 : ℝ) = 362880 := by exact_mod_cast (by decide : Nat.factorial 9 = 362880)
            rw [this]; norm_num
          · have : (Nat.factorial 10 : ℝ) = 3628800 := by exact_mod_cast (by decide : Nat.factorial 10 = 3628800)
            rw [this]; norm_num
          · have : (Nat.factorial 11 : ℝ) = 39916800 := by exact_mod_cast (by decide : Nat.factorial 11 = 39916800)
            rw [this]; norm_num
          · have : (Nat.factorial 12 : ℝ) = 479001600 := by exact_mod_cast (by decide : Nat.factorial 12 = 479001600)
            rw [this]; norm_num
          · have : (Nat.factorial 13 : ℝ) = 6227020800 := by exact_mod_cast (by decide : Nat.factorial 13 = 6227020800)
            rw [this]; norm_num
        refine (Finset.sum_le_sum fun k hk => hf k (Finset.mem_range.mp hk)).trans ?_
        norm_num [Finset.sum_range_succ]
      have htail : ∑ k ∈ Finset.range 22, (48 * ((10 + k : ℕ) + 1 : ℝ) / (Nat.factorial ((10 + k) + 4) : ℝ)) * (6 : ℝ)^(10 + k) ≤ 2 := by
        calc
          _ ≤ ∑ k ∈ Finset.range 22, (1/2 : ℝ)^k := by
            refine Finset.sum_le_sum fun k _ => ?_
            simpa only [Nat.add_sub_cancel_left] using hterm_ge (10 + k) (by omega)
          _ ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1/2 : ℝ) ≠ 1) 22]
            norm_num
      linarith only [hhead, htail]

private def ampCoeff (m : ℕ) : ℤ :=
  (if m % 2 == 0 then 1 else -1) * (24 * (2 * m + 2) * (ampScale : ℤ)) / (factorial (m + 4) : ℤ)

private theorem ampCoeff_error (m : ℕ) :
    ‖ampValue (ampCoeff m, 0) -
      (-1 : ℂ)^m * (24 * (2 * (m : ℂ) + 2) / (Nat.factorial (m + 4) : ℂ))‖ ≤ 1 / (ampScale : ℝ) := by
  have hsign : (if (m % 2 == 0) = true then (1 : ℝ) else -1) = (-1 : ℝ)^m := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hm : (k + k) % 2 = 0 := by omega
      simp [hm, ← two_mul, pow_mul]
    · have hm : (2 * k + 1) % 2 = 1 := by omega
      simp [hm, pow_add, pow_mul]
  have hreal : (-1 : ℂ)^m * (24 * (2 * (m : ℂ) + 2) / (Nat.factorial (m + 4) : ℂ)) =
      (((-1 : ℝ)^m * (24 * (2 * (m : ℝ) + 2) / (Nat.factorial (m + 4) : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal]
  have hval : ampValue (ampCoeff m, 0) = (((ampCoeff m : ℝ) / (ampScale : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [ampValue, Fixed.value, Complex.ofReal_re]
    · simp only [ampValue, Fixed.value, Int.cast_zero, zero_div, Complex.ofReal_im]
  rw [hval, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let num : ℤ := (if m % 2 == 0 then 1 else -1) * (24 * (2 * m + 2) * (ampScale : ℤ))
  have hfac : (factorial (m + 4) : ℕ) = Nat.factorial (m + 4) := positive_factorial (m + 4)
  have hid := intDiv_error num (Nat.factorial (m + 4)) (Nat.factorial_pos (m + 4))
  have hdiv : ampCoeff m = num / (Nat.factorial (m + 4) : ℤ) := by
    unfold ampCoeff num
    rw [hfac]
  rw [hdiv]
  have hnum : (num : ℝ) / (Nat.factorial (m + 4) : ℝ) / (ampScale : ℝ) =
      (-1 : ℝ)^m * (24 * (2 * (m : ℝ) + 2) / (Nat.factorial (m + 4) : ℝ)) := by
    dsimp [num]
    push_cast
    rw [hsign]
    have h1 : (ampScale : ℝ) = 340282366920938463463374607431768211456 := by norm_num [ampScale]
    have h2 : (ampScale : ℝ) = (2 : ℝ)^128 := by norm_num [ampScale]
    rw [← h1, ← h2]
    field_simp [ampScale_ne]
  rw [← hnum, abs_sub_comm, ← sub_div, abs_div, abs_of_pos ampScale_pos]
  exact div_le_div_of_nonneg_right hid ampScale_pos.le

private def ampHornerFrom (aP : Pair) (k : ℕ) : Pair :=
  ((List.range (32 - k)).map (fun m => ampCoeff (m + k))).reverse.foldl
    (fun acc c => add (c, 0) (ampCMul aP acc)) (0, 0)

private theorem ampHornerFrom_zero (aP : Pair) :
    ampHornerFrom aP 0 =
      ampCoeffs.reverse.foldl (fun acc c => add (c, 0) (ampCMul aP acc)) (0, 0) := by
  unfold ampHornerFrom
  have h : List.map (fun m => ampCoeff (m + 0)) (List.range (32 - 0)) = ampCoeffs := by
    rw [Nat.sub_zero]
    unfold ampCoeffs
    refine List.map_congr_left fun m _ => ?_
    simp only [Nat.add_zero, ampCoeff]
  rw [h]

private theorem ampHornerFrom_32 (aP : Pair) : ampHornerFrom aP 32 = (0, 0) := by
  simp [ampHornerFrom]

private theorem ampHornerFrom_step (aP : Pair) {k : ℕ} (hk : k < 32) :
    ampHornerFrom aP k = add (ampCoeff k, 0) (ampCMul aP (ampHornerFrom aP (k + 1))) := by
  unfold ampHornerFrom
  have hlen : 32 - k = (32 - (k + 1)) + 1 := by omega
  rw [hlen, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons,
    List.foldl_append]
  simp only [Nat.zero_add, List.foldl_cons, List.foldl_nil]
  have hmap : List.map ((fun m => ampCoeff (m + k)) ∘ Nat.succ) (List.range (32 - (k + 1))) =
      List.map (fun m => ampCoeff (m + (k + 1))) (List.range (32 - (k + 1))) := by
    refine List.map_congr_left fun m _ => ?_
    simp only [Function.comp_apply, show m + 1 + k = m + (k + 1) by omega]
  rw [hmap]

private theorem horner_step_norm {cP cE mP aP a acc ser : ℂ} {e1 e2 e3 e4 e5 e6 : ℝ}
    (h1 : ‖cP - cE‖ ≤ e1) (h2 : ‖mP - aP * acc‖ ≤ e2)
    (h3 : ‖aP‖ ≤ e3) (h4 : ‖acc - ser‖ ≤ e4)
    (h5 : ‖aP - a‖ ≤ e5) (h6 : ‖ser‖ ≤ e6)
    (he3 : 0 ≤ e3) (he5 : 0 ≤ e5) :
    ‖cP + mP - (cE + a * ser)‖ ≤ e1 + e2 + e3 * e4 + e5 * e6 := by
  have hsplit : cP + mP - (cE + a * ser) =
      (cP - cE) + (mP - aP * acc) + aP * (acc - ser) + (aP - a) * ser := by ring
  rw [hsplit]
  have hm1 : ‖aP * (acc - ser)‖ ≤ e3 * e4 := by
    rw [norm_mul]; exact mul_le_mul h3 h4 (norm_nonneg _) he3
  have hm2 : ‖(aP - a) * ser‖ ≤ e5 * e6 := by
    rw [norm_mul]; exact mul_le_mul h5 h6 (norm_nonneg _) he5
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) hm1)) hm2)

private theorem ampHorner_error {aP : Pair} {a : ℂ} (ha : ‖a‖ ≤ 6)
    (haP : ‖ampValue aP - a‖ ≤ 2 / (ampScale : ℝ)) :
    ∀ d : ℕ, d ≤ 32 →
      ‖ampValue (ampHornerFrom aP (32 - d)) - ampSeries a (32 - d)‖ ≤
        ((7 : ℝ)^d - 1) / 6 * (130 / (ampScale : ℝ)) := by
  have haP_norm : ‖ampValue aP‖ ≤ 7 := by
    have h2 : ‖ampValue aP‖ ≤ ‖a‖ + ‖ampValue aP - a‖ := by
      have := norm_add_le a (ampValue aP - a)
      rwa [add_sub_cancel] at this
    have h3 : (2 : ℝ) / (ampScale : ℝ) ≤ 1 := by norm_num [ampScale]
    linarith only [h2, ha, haP, h3]
  intro d hd
  induction d with
  | zero =>
    rw [Nat.sub_zero, ampHornerFrom_32]
    have h1 : ampValue (0, 0) = 0 := by apply Complex.ext <;> simp [ampValue, Fixed.value]
    have h2 : ampSeries a 32 = 0 := by simp only [ampSeries, Nat.sub_self, Finset.range_zero, Finset.sum_empty]
    rw [h1, h2, sub_self, norm_zero, pow_zero, sub_self, zero_div, zero_mul]
  | succ d ih =>
    have hd' : d ≤ 32 := by omega
    have hk : 32 - (d + 1) < 32 := by omega
    have hsucc : 32 - (d + 1) + 1 = 32 - d := by omega
    rw [ampHornerFrom_step aP hk, ampSeries_step a hk, hsucc, add_ampValue]
    have htri := horner_step_norm
      (ampCoeff_error (32 - (d + 1)))
      (cmul_ampScale_error aP (ampHornerFrom aP (32 - d)))
      haP_norm (ih hd') haP (ampSeries_norm ha (32 - d))
      (by norm_num) (by positivity)
    refine htri.trans ?_
    rw [pow_succ]
    have h123 : (1 : ℝ) / (ampScale : ℝ) + 2 / (ampScale : ℝ) + (2 / (ampScale : ℝ)) * 60 ≤
        130 / (ampScale : ℝ) := by
      have hnum : (1 : ℝ) + 2 + 2 * 60 ≤ 130 := by norm_num
      have hdiv := div_le_div_of_nonneg_right hnum ampScale_pos.le
      have hlhs : ((1 : ℝ) + 2 + 2 * 60) / (ampScale : ℝ) =
          (1 : ℝ) / (ampScale : ℝ) + 2 / (ampScale : ℝ) + (2 / (ampScale : ℝ)) * 60 := by ring
      rw [hlhs] at hdiv
      exact hdiv
    have hring : 7 * (((7 : ℝ)^d - 1) / 6 * (130 / (ampScale : ℝ))) + 130 / (ampScale : ℝ) =
        ((7 : ℝ)^d * 7 - 1) / 6 * (130 / (ampScale : ℝ)) := by ring
    linarith only [h123, hring]

private theorem ampTail_error {a : ℂ} (ha : ‖a‖ ≤ 6) :
    ‖(∑ m ∈ Finset.range 36,
        (-1 : ℂ)^m * (24 * (2 * (m : ℂ) + 2) / (Nat.factorial (m + 4) : ℂ)) * a^m) +
      48 * (-a)^36 / (Nat.factorial 39 : ℂ) - ampSeries a 0‖ ≤ 2 / 10^10 := by
  have hsplit : (∑ m ∈ Finset.range 36,
      (-1 : ℂ)^m * (24 * (2 * (m : ℂ) + 2) / (Nat.factorial (m + 4) : ℂ)) * a^m) - ampSeries a 0 =
      ∑ k ∈ Finset.range 4,
        (-1 : ℂ)^(32 + k) * (24 * (2 * ((32 + k : ℕ) : ℂ) + 2) / (Nat.factorial ((32 + k) + 4) : ℂ)) * a^(32 + k) := by
    unfold ampSeries
    simp only [Nat.sub_zero, Nat.add_zero, Nat.cast_zero, add_zero]
    rw [show (36 : ℕ) = 32 + 4 by decide, Finset.sum_range_add, add_sub_cancel_left]
  rw [add_sub_right_comm, hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∑ k ∈ Finset.range 4,
      (-1 : ℂ)^(32 + k) * (24 * (2 * ((32 + k : ℕ) : ℂ) + 2) / (Nat.factorial ((32 + k) + 4) : ℂ)) * a^(32 + k)‖ ≤
      4 * ((24 * 72 / (Nat.factorial 36 : ℝ)) * (6 : ℝ)^35) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ Finset.range 4, ((24 * 72 / (Nat.factorial 36 : ℝ)) * (6 : ℝ)^35) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk4 : k < 4 := Finset.mem_range.mp hk
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
        have hnonneg : 0 ≤ (24 * (2 * ((32 + k : ℕ) : ℝ) + 2) / (Nat.factorial ((32 + k) + 4) : ℝ)) := by positivity
        have hnorm : ‖(24 * (2 * ((32 + k : ℕ) : ℂ) + 2) / (Nat.factorial ((32 + k) + 4) : ℂ))‖ =
            24 * (2 * ((32 + k : ℕ) : ℝ) + 2) / (Nat.factorial ((32 + k) + 4) : ℝ) := by
          have hc : (24 * (2 * ((32 + k : ℕ) : ℂ) + 2) / (Nat.factorial ((32 + k) + 4) : ℂ)) =
              ((24 * (2 * ((32 + k : ℕ) : ℝ) + 2) / (Nat.factorial ((32 + k) + 4) : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hc, Complex.norm_real, Real.norm_of_nonneg hnonneg]
        rw [hnorm]
        have hnum : 24 * (2 * ((32 + k : ℕ) : ℝ) + 2) ≤ 24 * 72 := by
          have : ((32 + k : ℕ) : ℝ) ≤ 35 := by exact_mod_cast (show 32 + k ≤ 35 by omega)
          linarith
        have hfac : (Nat.factorial 36 : ℝ) ≤ (Nat.factorial ((32 + k) + 4) : ℝ) := by
          exact_mod_cast Nat.factorial_le (by omega)
        have hpow : ‖a‖^(32 + k) ≤ (6 : ℝ)^35 :=
          (pow_le_pow_left₀ (norm_nonneg _) ha (32 + k)).trans
            (pow_le_pow_right₀ (by norm_num) (by omega))
        exact mul_le_mul (div_le_div₀ (by positivity) hnum (by positivity) hfac) hpow (by positivity) (by positivity)
      _ = _ := by simp
  have h2 : ‖48 * (-a)^36 / (Nat.factorial 39 : ℂ)‖ ≤ 48 * (6 : ℝ)^36 / (Nat.factorial 39 : ℝ) := by
    rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    have h48 : ‖(48 : ℂ)‖ = 48 := by norm_num
    rw [h48]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 36) (by norm_num))
      (by positivity)
  have hfac_step : ∀ n d : ℕ, ((n + 1 : ℕ) : ℝ)^d * (Nat.factorial n : ℝ) ≤ (Nat.factorial (n + d) : ℝ) := by
    intro n d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul]
      have hle : ((n + 1 : ℕ) : ℝ) ≤ ((n + d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + d + 1)
      calc
        ((n + 1 : ℕ) : ℝ)^d * ((n + 1 : ℕ) : ℝ) * (Nat.factorial n : ℝ) =
          ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ)^d * (Nat.factorial n : ℝ)) := by ring
        _ ≤ ((n + d + 1 : ℕ) : ℝ) * (Nat.factorial (n + d) : ℝ) :=
            mul_le_mul hle ih (by positivity) (by positivity)
  have hf14 : (87178291200 : ℝ) ≤ (Nat.factorial 14 : ℝ) := by
    exact_mod_cast (by decide : 87178291200 ≤ Nat.factorial 14)
  have hf18 : (44 * 10^14 : ℝ) ≤ (Nat.factorial 18 : ℝ) := by
    have h := hfac_step 14 4
    have hpow : (44 * 10^14 : ℝ) ≤ (15 : ℝ)^4 * 87178291200 := by norm_num
    exact hpow.trans ((mul_le_mul_of_nonneg_left hf14 (by positivity)).trans (by simpa using h))
  have hf22 : (57 * 10^19 : ℝ) ≤ (Nat.factorial 22 : ℝ) := by
    have h := hfac_step 18 4
    have hpow : (57 * 10^19 : ℝ) ≤ (19 : ℝ)^4 * (44 * 10^14) := by norm_num
    exact hpow.trans ((mul_le_mul_of_nonneg_left hf18 (by positivity)).trans (by simpa using h))
  have hf26 : (15 * 10^25 : ℝ) ≤ (Nat.factorial 26 : ℝ) := by
    have h := hfac_step 22 4
    have hpow : (15 * 10^25 : ℝ) ≤ (23 : ℝ)^4 * (57 * 10^19) := by norm_num
    exact hpow.trans ((mul_le_mul_of_nonneg_left hf22 (by positivity)).trans (by simpa using h))
  have hf30 : (79 * 10^30 : ℝ) ≤ (Nat.factorial 30 : ℝ) := by
    have h := hfac_step 26 4
    have hpow : (79 * 10^30 : ℝ) ≤ (27 : ℝ)^4 * (15 * 10^25) := by norm_num
    exact hpow.trans ((mul_le_mul_of_nonneg_left hf26 (by positivity)).trans (by simpa using h))
  have hf34 : (72 * 10^36 : ℝ) ≤ (Nat.factorial 34 : ℝ) := by
    have h := hfac_step 30 4
    have hpow : (72 * 10^36 : ℝ) ≤ (31 : ℝ)^4 * (79 * 10^30) := by norm_num
    exact hpow.trans ((mul_le_mul_of_nonneg_left hf30 (by positivity)).trans (by simpa using h))
  have hf36 : (88 * 10^39 : ℝ) ≤ (Nat.factorial 36 : ℝ) := by
    have h := hfac_step 34 2
    have hpow : (88 * 10^39 : ℝ) ≤ (35 : ℝ)^2 * (72 * 10^36) := by norm_num
    exact hpow.trans ((mul_le_mul_of_nonneg_left hf34 (by positivity)).trans (by simpa using h))
  have hf39 : (4 * 10^45 : ℝ) ≤ (Nat.factorial 39 : ℝ) := by
    have h := hfac_step 36 3
    have hpow : (4 * 10^45 : ℝ) ≤ (37 : ℝ)^3 * (88 * 10^39) := by norm_num
    exact hpow.trans ((mul_le_mul_of_nonneg_left hf36 (by positivity)).trans (by simpa using h))
  have h1' : 4 * ((24 * 72 / (Nat.factorial 36 : ℝ)) * (6 : ℝ)^35) ≤ 4 * ((24 * 72 / (88 * 10^39 : ℝ)) * (6 : ℝ)^35) := by
    gcongr
  have h2' : 48 * (6 : ℝ)^36 / (Nat.factorial 39 : ℝ) ≤ 48 * (6 : ℝ)^36 / (4 * 10^45 : ℝ) := by
    gcongr
  refine (add_le_add (h1.trans h1') (h2.trans h2')).trans ?_
  norm_num

theorem ampPoly_error {gCode : ℕ} (hl : 10 * denominator ≤ gCode) (hu : gCode ≤ 1200000 * denominator) :
    ‖value (ampPoly gCode) - amplitudePolynomial 0.00000486 ((gCode : ℝ) / (denominator : ℝ)) 40‖ ≤
      5 / 10^11 := by
  let g : ℝ := (gCode : ℝ) / (denominator : ℝ)
  have hgl : 10 ≤ g := by
    dsimp [g]; rw [le_div_iff₀ (by norm_num [denominator])]
    exact_mod_cast hl
  have hgu : g ≤ 1200000 := by
    dsimp [g]; rw [div_le_iff₀ (by norm_num [denominator])]
    exact_mod_cast hu
  let z : ℂ := linePoint g
  let a : ℂ := (0.00000486 : ℂ) * z
  have hz_norm : 10 ≤ ‖z‖ := by
    have him : z.im = g := by simp [z, linePoint, Complex.mul_im]
    exact (hgl.trans (by rw [him, abs_of_nonneg (by linarith)])).trans (Complex.abs_im_le_norm z)
  have ha_norm : ‖a‖ ≤ 6 := by
    refine (Complex.norm_le_abs_re_add_abs_im a).trans ?_
    have hre : a.re = 0.00000486 / 2 := by
      simp [a, z, linePoint, Complex.mul_re]; ring
    have him : a.im = 0.00000486 * g := by
      simp [a, z, linePoint, Complex.mul_im]
    rw [hre, him, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
    linarith
  let aP : Pair :=
    ((486 : ℤ) * (ampScale : ℤ) / 200000000,
     (486 : ℤ) * (gCode : ℤ) * (ampScale : ℤ) / ((100000000 : ℤ) * denominator))
  let zP : Pair :=
    ((ampScale : ℤ) / 2, (gCode : ℤ) * (ampScale : ℤ) / denominator)
  have haP : ‖ampValue aP - a‖ ≤ 2 / (ampScale : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : a.re = ((486 : ℤ) * (ampScale : ℤ) : ℝ) / (200000000 : ℝ) / (ampScale : ℝ) := by
      simp [a, z, linePoint, Complex.mul_re]; field_simp [ampScale_ne]; norm_num
    have him : a.im = ((486 : ℤ) * (gCode : ℤ) * (ampScale : ℤ) : ℝ) / ((100000000 * denominator : ℕ) : ℝ) / (ampScale : ℝ) := by
      simp [a, z, g, linePoint, Complex.mul_im]; field_simp [ampScale_ne, show (denominator : ℝ) ≠ 0 by norm_num [denominator]]; norm_num
    simp only [ampValue, Fixed.value, aP, Complex.sub_re, Complex.sub_im]
    rw [hre, him]
    have e1 : |((((486 : ℤ) * (ampScale : ℤ) / (200000000 : ℤ) : ℤ) : ℝ)) / (ampScale : ℝ) -
        ((486 : ℤ) * (ampScale : ℤ) : ℝ) / (200000000 : ℝ) / (ampScale : ℝ)| ≤ 1 / (ampScale : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos ampScale_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right (by norm_num [ampScale]) ampScale_pos.le
    have e2 : |((((486 : ℤ) * (gCode : ℤ) * (ampScale : ℤ) / ((100000000 : ℤ) * denominator) : ℤ) : ℝ)) / (ampScale : ℝ) -
        ((486 : ℤ) * (gCode : ℤ) * (ampScale : ℤ) : ℝ) / ((100000000 * denominator : ℕ) : ℝ) / (ampScale : ℝ)| ≤ 1 / (ampScale : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos ampScale_pos, abs_sub_comm]
      have hid := intDiv_error ((486 : ℤ) * (gCode : ℤ) * (ampScale : ℤ)) (100000000 * denominator) (by norm_num [denominator])
      have hcast2 : (((100000000 : ℕ) * denominator : ℕ) : ℤ) = (100000000 : ℤ) * (denominator : ℤ) := by norm_num [denominator]
      rw [hcast2] at hid
      exact div_le_div_of_nonneg_right (by simpa using hid) ampScale_pos.le
    linarith only [e1, e2]
  have hzP : ‖ampValue zP - z‖ ≤ 2 / (ampScale : ℝ) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hre : z.re = ((ampScale : ℤ) : ℝ) / (2 : ℝ) / (ampScale : ℝ) := by
      simp [z, linePoint]; field_simp [ampScale_ne]; norm_num
    have him : z.im = ((gCode : ℤ) * (ampScale : ℤ) : ℝ) / (denominator : ℝ) / (ampScale : ℝ) := by
      simp [z, g, linePoint, Complex.mul_im]; field_simp [ampScale_ne, show (denominator : ℝ) ≠ 0 by norm_num [denominator]]; norm_num
    simp only [ampValue, Fixed.value, zP, Complex.sub_re, Complex.sub_im]
    rw [hre, him]
    have e1 : |((((ampScale : ℤ) / (2 : ℤ) : ℤ) : ℝ)) / (ampScale : ℝ) -
        ((ampScale : ℤ) : ℝ) / (2 : ℝ) / (ampScale : ℝ)| ≤ 1 / (ampScale : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos ampScale_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right (by simpa using intDiv_error (ampScale : ℤ) 2 (by norm_num)) ampScale_pos.le
    have e2 : |((((gCode : ℤ) * (ampScale : ℤ) / (denominator : ℤ) : ℤ) : ℝ)) / (ampScale : ℝ) -
        ((gCode : ℤ) * (ampScale : ℤ) : ℝ) / (denominator : ℝ) / (ampScale : ℝ)| ≤ 1 / (ampScale : ℝ) := by
      rw [← sub_div, abs_div, abs_of_pos ampScale_pos, abs_sub_comm]
      exact div_le_div_of_nonneg_right (by simpa using intDiv_error ((gCode : ℤ) * (ampScale : ℤ)) denominator (by norm_num [denominator])) ampScale_pos.le
    linarith only [e1, e2]
  let sP : Pair := ampCoeffs.reverse.foldl (fun acc c => add (c, 0) (ampCMul aP acc)) (0, 0)
  let sExact : ℂ := (∑ m ∈ Finset.range 36,
      (-1 : ℂ)^m * (24 * (2 * (m : ℂ) + 2) / (Nat.factorial (m + 4) : ℂ)) * a^m) +
      48 * (-a)^36 / (Nat.factorial 39 : ℂ)
  have hsP : ‖ampValue sP - sExact‖ ≤ 3 / 10^10 := by
    have h1 := ampHorner_error ha_norm haP 32 (le_refl _)
    rw [Nat.sub_self, ampHornerFrom_zero] at h1
    have h2 := ampTail_error ha_norm
    have h3 := norm_add_le (ampValue sP - ampSeries a 0) (ampSeries a 0 - sExact)
    rw [sub_add_sub_cancel, norm_sub_rev (ampSeries a 0) sExact] at h3
    refine h3.trans ((add_le_add h1 h2).trans ?_)
    norm_num [ampScale]
  have hs_norm : ‖sExact‖ ≤ 100 := by
    have h1 := ampSeries_norm ha_norm 0
    have h2 : ‖sExact - ampSeries a 0‖ ≤ 2 / 10^10 := ampTail_error ha_norm
    have h3 := norm_add_le (sExact - ampSeries a 0) (ampSeries a 0)
    rw [sub_add_cancel] at h3
    linarith only [h1, h2, h3]
  have hdiv := cdiv_ampScale_error sP zP hz_norm hzP hs_norm hsP
  have hshift := ampScale_div_2_pow_68 (ampCDiv sP zP)
  have hser := amplitudePolynomial_eq_series 0.00000486 g (by norm_num) (by linarith)
  have hser' : amplitudePolynomial 0.00000486 g 40 = sExact / z := hser
  rw [show ((gCode : ℝ) / (denominator : ℝ)) = g from rfl, hser']
  unfold ampPoly
  dsimp only
  have hcomb := norm_add_le
    (value ((ampCDiv sP zP).1 / (2^68 : ℤ), (ampCDiv sP zP).2 / (2^68 : ℤ)) - ampValue (ampCDiv sP zP))
    (ampValue (ampCDiv sP zP) - sExact / z)
  rw [sub_add_sub_cancel] at hcomb
  exact hcomb.trans ((add_le_add hshift hdiv).trans (by norm_num [scale]))

private theorem phaseTerm_error (x : ℤ) (j : ℕ) :
    ‖value (phaseTerm x j) - (((x : ℝ) / (scale : ℝ) : ℂ) * I)^j / (Nat.factorial j : ℂ)‖ ≤
      1 / (scale : ℝ) := by
  unfold phaseTerm
  rw [rotate_value]
  have hfac : (factorial j : ℕ) = Nat.factorial j := positive_factorial j
  have hden_pos : 0 < scale^j * Nat.factorial j :=
    mul_pos (pow_pos (by decide) j) (Nat.factorial_pos j)
  have hval : value ((x^j * (scale : ℤ)) / ((scale : ℤ)^j * (factorial j : ℤ)), 0) =
      (((((x^j * (scale : ℤ)) / ((scale : ℤ)^j * (factorial j : ℤ)) : ℤ) : ℝ) / (scale : ℝ) : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [value, Fixed.value, Complex.ofReal_re]
    · simp only [value, Fixed.value, Int.cast_zero, zero_div, Complex.ofReal_im]
  rw [hval, mul_pow, ← div_mul_eq_mul_div, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  have hreal : ((((x : ℝ) / (scale : ℝ) : ℂ))^j / (Nat.factorial j : ℂ)) =
      ((((x : ℝ) / (scale : ℝ))^j / (Nat.factorial j : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hnum : ((x^j * (scale : ℤ) : ℤ) : ℝ) / ((scale^j * Nat.factorial j : ℕ) : ℝ) / (scale : ℝ) =
      ((x : ℝ) / (scale : ℝ))^j / (Nat.factorial j : ℝ) := by
    push_cast
    rw [div_pow]
    field_simp [scale_ne, (show (Nat.factorial j : ℝ) ≠ 0 by positivity)]
    norm_num
  rw [← hnum, abs_sub_comm, ← sub_div, abs_div, abs_of_pos scale_pos]
  have hid := intDiv_error (x^j * (scale : ℤ)) (scale^j * Nat.factorial j) hden_pos
  have hcast : ((scale^j * Nat.factorial j : ℕ) : ℤ) = (scale : ℤ)^j * (factorial j : ℤ) := by
    rw [hfac]; push_cast; rfl
  rw [hcast] at hid
  exact div_le_div_of_nonneg_right hid scale_pos.le

private theorem phaseSum_eq (x : ℤ) (n : ℕ) :
    value ((List.range n).foldl (fun acc j => add acc (phaseTerm x j)) (0, 0)) =
      ∑ j ∈ Finset.range n, value (phaseTerm x j) := by
  induction n with
  | zero => simp [zero_value]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, add_value, ih,
      Finset.sum_range_succ]

private theorem unitPhase_drift (a b : ℝ) : ‖unitPhase a - unitPhase b‖ ≤ 2 * |a - b| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [unitPhase, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, two_mul]
  exact add_le_add (Real.abs_cos_sub_cos_le a b) (Real.abs_sin_sub_sin_le a b)

theorem phaseApprox_error (originNum centerNum : ℤ) (w : ℕ)
    (hcenter : |centerNum| ≤ (scale : ℤ))
    (hg : rowGuard originNum centerNum w = true) :
    ‖value (phaseApprox originNum centerNum w) -
      unitPhase (gamma w * ((originNum : ℝ) / (scale : ℝ)) -
        (bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ)))‖ ≤ 1 / 10^10 := by
  unfold rowGuard at hg
  simp only [decide_eq_true_eq] at hg
  obtain ⟨_, _, hbin, hturns, hph, _⟩ := hg
  let x : ℤ := phaseNum originNum centerNum w
  let xr : ℝ := (x : ℝ) / (scale : ℝ)
  have hxr : |xr| ≤ 1 := by
    dsimp [xr, x]
    rw [abs_div, abs_of_pos scale_pos, div_le_one scale_pos]
    have h1 : ((phaseNum originNum centerNum w).natAbs : ℝ) ≤ (scale : ℝ) := by exact_mod_cast hph
    simpa [Int.cast_abs] using h1
  have hz_norm : ‖(xr : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hxr
  have htaylor : ‖Complex.exp ((xr : ℂ) * I) -
      ∑ j ∈ Finset.range 14, ((xr : ℂ) * I)^j / (Nat.factorial j : ℂ)‖ ≤ 2 / 10^11 := by
    have hb := Complex.exp_bound hz_norm (by decide : 0 < 14)
    have hpow : ‖(xr : ℂ) * I‖^14 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz_norm
    have hf14 : (Nat.factorial 14 : ℝ) = 87178291200 := by
      exact_mod_cast (by decide : Nat.factorial 14 = 87178291200)
    refine hb.trans ?_
    calc
      ‖(xr : ℂ) * I‖^14 * (((14 : ℕ).succ : ℝ) / ((Nat.factorial 14 : ℝ) * 14))
        ≤ 1 * (((14 : ℕ).succ : ℝ) / ((Nat.factorial 14 : ℝ) * 14)) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ ≤ 2 / 10^11 := by rw [hf14]; norm_num
  have hsum_err : ‖value ((List.range 14).foldl (fun acc j => add acc (phaseTerm x j)) (0, 0)) -
      ∑ j ∈ Finset.range 14, ((xr : ℂ) * I)^j / (Nat.factorial j : ℂ)‖ ≤ 14 / (scale : ℝ) := by
    rw [phaseSum_eq, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range 14, (1 : ℝ) / (scale : ℝ) :=
        Finset.sum_le_sum fun j _ => by simpa [xr] using phaseTerm_error x j
      _ = 14 / (scale : ℝ) := by simp [div_eq_mul_inv]
  have hrot : ‖value (phaseApprox originNum centerNum w) -
      unitPhase (xr + (turns w : ℝ) * (Real.pi / 2))‖ ≤ 14 / (scale : ℝ) + 2 / 10^11 := by
    unfold phaseApprox
    rw [rotate_value]
    have hup : unitPhase (xr + (turns w : ℝ) * (Real.pi / 2)) =
        Complex.exp ((xr : ℂ) * I) * I^(turns w) := by
      rw [← phase_quarter (turns w)]
      unfold unitPhase
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hup, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    have htri := norm_add_le
      (value ((List.range 14).foldl (fun acc j => add acc (phaseTerm x j)) (0, 0)) -
        ∑ j ∈ Finset.range 14, ((xr : ℂ) * I)^j / (Nat.factorial j : ℂ))
      ((∑ j ∈ Finset.range 14, ((xr : ℂ) * I)^j / (Nat.factorial j : ℂ)) -
        Complex.exp ((xr : ℂ) * I))
    rw [sub_add_sub_cancel, norm_sub_rev (∑ j ∈ Finset.range 14, _)] at htri
    exact htri.trans (add_le_add hsum_err htaylor)
  -- Phase argument reduction error
  have harg : |xr + (turns w : ℝ) * (Real.pi / 2) -
      (gamma w * ((originNum : ℝ) / (scale : ℝ)) -
        (bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ)))| ≤ 41000000 / (scale : ℝ) := by
    obtain ⟨hpi2, hpiHalf⟩ := pi_bounds
    have hc_abs : |(centerNum : ℝ) / (scale : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos scale_pos, div_le_one scale_pos]
      have hcR : ((|centerNum| : ℤ) : ℝ) ≤ ((scale : ℤ) : ℝ) := Int.cast_le.mpr hcenter
      have hs : ((scale : ℤ) : ℝ) = (scale : ℝ) := by norm_num [scale]
      rw [Int.cast_abs, hs] at hcR
      exact hcR
    have e1 := intDiv_scaled ((gammaCode w : ℤ) * originNum) denominator (by norm_num [denominator])
    have e2 := intDiv_scaled ((bin w : ℤ) * twoPiNum * centerNum) scale (by decide)
    have hsplit : xr + (turns w : ℝ) * (Real.pi / 2) -
        (gamma w * ((originNum : ℝ) / (scale : ℝ)) -
          (bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ))) =
        ((((gammaCode w : ℤ) * originNum / (denominator : ℤ) : ℤ) : ℝ) / (scale : ℝ) -
          ((gammaCode w : ℤ) * originNum : ℝ) / (denominator : ℝ) / (scale : ℝ)) -
        ((((bin w : ℤ) * twoPiNum * centerNum / (scale : ℤ) : ℤ) : ℝ) / (scale : ℝ) -
          ((bin w : ℤ) * twoPiNum * centerNum : ℝ) / (scale : ℝ) / (scale : ℝ)) +
        (bin w : ℝ) * (2 * Real.pi - (twoPiNum : ℝ) / (scale : ℝ)) * ((centerNum : ℝ) / (scale : ℝ)) +
        (turns w : ℝ) * (Real.pi / 2 - (halfPiNum : ℝ) / (scale : ℝ)) := by
      dsimp [xr, x, phaseNum, gamma]
      push_cast
      ring
    rw [hsplit]
    have hbinR : (bin w : ℝ) ≤ 180250 := by exact_mod_cast hbin.le
    have hturnsR : (turns w : ℝ) ≤ 40000000 := by exact_mod_cast hturns.le
    have t1 : |(((gammaCode w : ℤ) * originNum / (denominator : ℤ) : ℤ) : ℝ) / (scale : ℝ) -
        ((gammaCode w : ℤ) * originNum : ℝ) / (denominator : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
      rw [abs_sub_comm]; simpa using e1
    have t2 : |(((bin w : ℤ) * twoPiNum * centerNum / (scale : ℤ) : ℤ) : ℝ) / (scale : ℝ) -
        ((bin w : ℤ) * twoPiNum * centerNum : ℝ) / (scale : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
      rw [abs_sub_comm]; simpa using e2
    have t3 : |(bin w : ℝ) * (2 * Real.pi - (twoPiNum : ℝ) / (scale : ℝ)) * ((centerNum : ℝ) / (scale : ℝ))| ≤
        180250 * (1 / (scale : ℝ)) * 1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (mul_le_mul hbinR hpi2 (abs_nonneg _) (by norm_num)) hc_abs (abs_nonneg _) (by positivity)
    have t4 : |(turns w : ℝ) * (Real.pi / 2 - (halfPiNum : ℝ) / (scale : ℝ))| ≤
        40000000 * (1 / (scale : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul hturnsR hpiHalf (abs_nonneg _) (by norm_num)
    refine ((abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add t1 t2)) t3)) t4)).trans ?_
    have hpos : (0 : ℝ) < (scale : ℝ) := scale_pos
    have : (1 : ℝ) + 1 + 180250 * 1 * 1 + 40000000 * 1 ≤ 41000000 := by norm_num
    have hd := div_le_div_of_nonneg_right this hpos.le
    linarith only [hd]
  have hdrift := (unitPhase_drift _ _).trans (mul_le_mul_of_nonneg_left harg (by norm_num))
  have hcomb := norm_add_le
    (value (phaseApprox originNum centerNum w) - unitPhase (xr + (turns w : ℝ) * (Real.pi / 2)))
    (unitPhase (xr + (turns w : ℝ) * (Real.pi / 2)) -
      unitPhase (gamma w * ((originNum : ℝ) / (scale : ℝ)) -
        (bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ))))
  rw [sub_add_sub_cancel] at hcomb
  refine hcomb.trans ((add_le_add hrot hdrift).trans ?_)
  norm_num [scale]

theorem residual_error (originNum centerNum : ℤ) (w : ℕ)
    (hg : rowGuard originNum centerNum w = true) :
    |residual w - (gamma w - (bin w : ℝ) * (2 * Real.pi))| ≤ 1 / 10^12 := by
  unfold rowGuard at hg
  simp only [decide_eq_true_eq] at hg
  obtain ⟨_, _, hbin, _, _, _⟩ := hg
  obtain ⟨hpi2, _⟩ := pi_bounds
  have e1 := intDiv_scaled ((gammaCode w : ℤ) * (scale : ℤ)) denominator (by norm_num [denominator])
  have hsplit : residual w - (gamma w - (bin w : ℝ) * (2 * Real.pi)) =
      ((((gammaCode w : ℤ) * (scale : ℤ) / (denominator : ℤ) : ℤ) : ℝ) / (scale : ℝ) -
        ((gammaCode w : ℤ) * (scale : ℤ) : ℝ) / (denominator : ℝ) / (scale : ℝ)) +
      (bin w : ℝ) * (2 * Real.pi - (twoPiNum : ℝ) / (scale : ℝ)) := by
    dsimp [residual, residualNum, gamma]
    push_cast
    field_simp [scale_ne]
    ring
  rw [hsplit]
  have t1 : |(((gammaCode w : ℤ) * (scale : ℤ) / (denominator : ℤ) : ℤ) : ℝ) / (scale : ℝ) -
      ((gammaCode w : ℤ) * (scale : ℤ) : ℝ) / (denominator : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
    rw [abs_sub_comm]; simpa using e1
  have hbinR : (bin w : ℝ) ≤ 180250 := by exact_mod_cast hbin.le
  have t2 : |(bin w : ℝ) * (2 * Real.pi - (twoPiNum : ℝ) / (scale : ℝ))| ≤
      180250 * (1 / (scale : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul hbinR hpi2 (abs_nonneg _) (by norm_num)
  refine ((abs_add_le _ _).trans (add_le_add t1 t2)).trans ?_
  norm_num [scale]

private theorem l1Distance_norm (A B : Pair) :
    ‖value A - value B‖ ≤ (l1Distance A B : ℝ) / (scale : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [value, Fixed.value, l1Distance, Complex.sub_re, Complex.sub_im,
    ← sub_div, abs_div, abs_of_pos scale_pos, ← add_div, Nat.cast_add, Nat.cast_natAbs,
    Int.cast_abs, Int.cast_sub, le_refl]

private theorem residual_pow_bound {r : ℝ} (hr : |r| ≤ 3.143) {p : ℕ} (hp : p < 7) :
    |r|^p / (Nat.factorial p : ℝ) ≤ 6 := by
  have hpow : |r|^p ≤ (3.143 : ℝ)^p := pow_le_pow_left₀ (abs_nonneg _) hr p
  refine (div_le_div_of_nonneg_right hpow (by positivity)).trans ?_
  interval_cases p <;> norm_num [Nat.factorial]

private theorem pow_sub_pow_le {x y M : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hM : 0 ≤ M) (p : ℕ) :
    |x^p - y^p| ≤ (p : ℝ) * M^(p - 1) * |x - y| := by
  induction p with
  | zero => simp
  | succ p ih =>
    cases p with
    | zero => simp
    | succ p =>
      have hsplit : x^(p + 2) - y^(p + 2) = x * (x^(p + 1) - y^(p + 1)) + (x - y) * y^(p + 1) := by ring
      rw [hsplit]
      have h1 : |x * (x^(p + 1) - y^(p + 1))| ≤ M * (((p + 1 : ℕ) : ℝ) * M^p * |x - y|) := by
        rw [abs_mul]
        exact mul_le_mul hx (by simpa using ih) (abs_nonneg _) hM
      have h2 : |(x - y) * y^(p + 1)| ≤ |x - y| * M^(p + 1) := by
        rw [abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hy (p + 1)) (abs_nonneg _)
      refine ((abs_add_le _ _).trans (add_le_add h1 h2)).trans ?_
      rw [show p + 1 + 1 - 1 = p + 1 by omega, pow_succ M p]
      push_cast
      have hring : M * (((p : ℝ) + 1) * M^p * |x - y|) + |x - y| * (M^p * M) =
          ((p : ℝ) + 1 + 1) * (M^p * M) * |x - y| := by ring
      linarith only [hring]

theorem moment_error (originNum centerNum : ℤ) (amp : Pair) (w p : ℕ)
    (hcenter : |centerNum| ≤ (scale : ℤ))
    (hg : rowGuard originNum centerNum w = true)
    (hamp : l1Distance (ampPoly (gammaCode w)) amp ≤ scale / 10000000000)
    (hp : p < 7)
    (ha_norm : ‖amplitudePolynomial 0.00000486 (gamma w) 40‖ ≤ 1 / 4) :
    ‖value (moment originNum centerNum amp w p) -
      amplitudePolynomial 0.00000486 (gamma w) 40 *
        unitPhase (gamma w * ((originNum : ℝ) / (scale : ℝ)) -
          (bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ))) *
        ((((gamma w - (bin w : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I)^p / (Nat.factorial p : ℂ))‖ ≤
      12 / 10^10 := by
  have hg' := hg
  unfold rowGuard at hg'
  simp only [decide_eq_true_eq] at hg'
  obtain ⟨hg_lo, hg_hi, _, _, _, hres_cap⟩ := hg'
  let aExact : ℂ := amplitudePolynomial 0.00000486 (gamma w) 40
  let phExact : ℂ := unitPhase (gamma w * ((originNum : ℝ) / (scale : ℝ)) -
      (bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ)))
  let rExact : ℝ := gamma w - (bin w : ℝ) * (2 * Real.pi)
  have hamp_err : ‖value amp - aExact‖ ≤ 15 / 10^11 := by
    have h1 : ‖value (ampPoly (gammaCode w)) - aExact‖ ≤ 5 / 10^11 :=
      ampPoly_error hg_lo hg_hi
    have h2 : ‖value amp - value (ampPoly (gammaCode w))‖ ≤ 1 / 10^10 := by
      rw [norm_sub_rev]
      refine (l1Distance_norm (ampPoly (gammaCode w)) amp).trans ?_
      have hdiv : ((l1Distance (ampPoly (gammaCode w)) amp : ℕ) : ℝ) ≤ (scale : ℝ) / 10000000000 := by
        have hle : (l1Distance (ampPoly (gammaCode w)) amp : ℝ) ≤ ((scale / 10000000000 : ℕ) : ℝ) := by
          exact_mod_cast hamp
        have hfl : ((scale / 10000000000 : ℕ) : ℝ) * 10000000000 ≤ (scale : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self scale 10000000000
        exact hle.trans ((le_div_iff₀ (by norm_num)).2 hfl)
      exact (div_le_div_of_nonneg_right hdiv scale_pos.le).trans (by
        have hpos : (0 : ℝ) < (scale : ℝ) := scale_pos
        rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hpos])
    have htri := norm_add_le (value amp - value (ampPoly (gammaCode w))) (value (ampPoly (gammaCode w)) - aExact)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans ((add_le_add h2 h1).trans (by norm_num))
  have hph_err : ‖value (phaseApprox originNum centerNum w) - phExact‖ ≤ 1 / 10^10 :=
    phaseApprox_error originNum centerNum w hcenter hg
  have hph_norm : ‖phExact‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hamp_norm : ‖value amp‖ ≤ 1 / 3 := by
    have htri := norm_add_le (value amp - aExact) aExact
    rw [sub_add_cancel] at htri
    have ha' : ‖aExact‖ ≤ 1 / 4 := ha_norm
    linarith only [htri, hamp_err, ha']
  let zP : Pair := rotate p (cmul amp (phaseApprox originNum centerNum w))
  have hbase_err : ‖value (cmul amp (phaseApprox originNum centerNum w)) - aExact * phExact‖ ≤ 19 / 10^11 := by
    have hsplit : value (cmul amp (phaseApprox originNum centerNum w)) - aExact * phExact =
        (value (cmul amp (phaseApprox originNum centerNum w)) -
          value amp * value (phaseApprox originNum centerNum w)) +
        value amp * (value (phaseApprox originNum centerNum w) - phExact) +
        (value amp - aExact) * phExact := by ring
    rw [hsplit]
    have e1 := cmul_scale_error amp (phaseApprox originNum centerNum w)
    have e2 : ‖value amp * (value (phaseApprox originNum centerNum w) - phExact)‖ ≤ (1 / 3) * (1 / 10^10) := by
      rw [norm_mul]; exact mul_le_mul hamp_norm hph_err (norm_nonneg _) (by norm_num)
    have e3 : ‖(value amp - aExact) * phExact‖ ≤ 15 / 10^11 := by
      rw [norm_mul, hph_norm, mul_one]; exact hamp_err
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add e1 e2)) e3)).trans ?_
    norm_num [scale]
  have hzP_err : ‖value zP - aExact * phExact * I^p‖ ≤ 19 / 10^11 := by
    dsimp [zP]
    rw [rotate_value, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    exact hbase_err
  have hzP_norm : ‖value zP‖ ≤ 1 / 3 := by
    have h1 : ‖aExact * phExact * I^p‖ ≤ 1 / 4 := by
      rw [norm_mul, norm_mul, hph_norm, norm_pow, Complex.norm_I, one_pow, mul_one, mul_one]
      exact ha_norm
    have htri := norm_add_le (value zP - aExact * phExact * I^p) (aExact * phExact * I^p)
    rw [sub_add_cancel] at htri
    linarith only [htri, hzP_err, h1]
  have hr_err : |residual w - rExact| ≤ 1 / 10^12 := residual_error originNum centerNum w hg
  have hr_abs : |residual w| ≤ 3.142 := by
    unfold residual
    rw [abs_div, abs_of_pos scale_pos, div_le_iff₀ scale_pos]
    have h1 : ((residualNum w).natAbs : ℝ) ≤ ((3142000 * scale / 1000000 : ℕ) : ℝ) := by
      exact_mod_cast hres_cap
    have h2 : ((3142000 * scale / 1000000 : ℕ) : ℝ) * 1000000 ≤ ((3142000 * scale : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (3142000 * scale) 1000000
    have h3 : |(residualNum w : ℝ)| = ((residualNum w).natAbs : ℝ) := by simp [Int.cast_abs]
    rw [h3]
    push_cast at h2
    linarith only [h1, h2]
  have hrE_abs : |rExact| ≤ 3.143 := by
    have htri := abs_sub_abs_le_abs_sub rExact (residual w)
    rw [abs_sub_comm rExact (residual w)] at htri
    linarith only [htri, hr_abs, hr_err]
  -- Moment rounding error: (zP.1 * a / b, zP.2 * a / b)
  let aInt : ℤ := (residualNum w)^p
  let bNat : ℕ := scale^p * Nat.factorial p
  have hb_pos : 0 < bNat := mul_pos (pow_pos (by decide) p) (Nat.factorial_pos p)
  have hfac : (factorial p : ℕ) = Nat.factorial p := positive_factorial p
  have hround : ‖value (moment originNum centerNum amp w p) -
      value zP * (((residual w)^p / (Nat.factorial p : ℝ) : ℝ) : ℂ)‖ ≤ 2 / (scale : ℝ) := by
    have hmul : value zP * (((residual w)^p / (Nat.factorial p : ℝ) : ℝ) : ℂ) =
        (((zP.1 : ℝ) * (aInt : ℝ) / (bNat : ℝ) / (scale : ℝ) : ℝ) : ℂ) +
        (((zP.2 : ℝ) * (aInt : ℝ) / (bNat : ℝ) / (scale : ℝ) : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp only [value, Fixed.value, residual, aInt, bNat, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero]
        push_cast; rw [div_pow]; field_simp [scale_ne, (show (Nat.factorial p : ℝ) ≠ 0 by positivity)]; ring
      · simp only [value, Fixed.value, residual, aInt, bNat, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
        push_cast; rw [div_pow]
        field_simp [scale_ne, (show (Nat.factorial p : ℝ) ≠ 0 by positivity)]
    rw [hmul]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hb_cast : (bNat : ℤ) = (scale : ℤ)^p * (factorial p : ℤ) := by
      dsimp [bNat]; rw [hfac]
    have e1 : |(((zP.1 * aInt / ((scale : ℤ)^p * (factorial p : ℤ)) : ℤ) : ℝ) / (scale : ℝ)) -
        (zP.1 : ℝ) * (aInt : ℝ) / (bNat : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
      rw [← hb_cast, abs_sub_comm]
      simpa using intDiv_scaled (zP.1 * aInt) bNat hb_pos
    have e2 : |(((zP.2 * aInt / ((scale : ℤ)^p * (factorial p : ℤ)) : ℤ) : ℝ) / (scale : ℝ)) -
        (zP.2 : ℝ) * (aInt : ℝ) / (bNat : ℝ) / (scale : ℝ)| ≤ 1 / (scale : ℝ) := by
      rw [← hb_cast, abs_sub_comm]
      simpa using intDiv_scaled (zP.2 * aInt) bNat hb_pos
    simp only [moment, value, Fixed.value, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add] at e1 e2 ⊢
    change |(((zP.1 * aInt / ((scale : ℤ)^p * (factorial p : ℤ)) : ℤ) : ℝ) / (scale : ℝ)) -
        (zP.1 : ℝ) * (aInt : ℝ) / (bNat : ℝ) / (scale : ℝ)| +
      |(((zP.2 * aInt / ((scale : ℤ)^p * (factorial p : ℤ)) : ℤ) : ℝ) / (scale : ℝ)) -
        (zP.2 : ℝ) * (aInt : ℝ) / (bNat : ℝ) / (scale : ℝ)| ≤ 2 / (scale : ℝ)
    linarith only [e1, e2]
  have hrpow_err : |(residual w)^p / (Nat.factorial p : ℝ) - rExact^p / (Nat.factorial p : ℝ)| ≤ 1 / 10^10 := by
    rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial p)]
    have hdiff := pow_sub_pow_le (hr_abs.trans (by norm_num : (3.142 : ℝ) ≤ 3.143)) hrE_abs (by norm_num) p
    have h1 : |(residual w)^p - rExact^p| / (Nat.factorial p : ℝ) ≤
        ((p : ℝ) * (3.143 : ℝ)^(p - 1) * (1 / 10^12)) / (Nat.factorial p : ℝ) :=
      div_le_div_of_nonneg_right
        (hdiff.trans (mul_le_mul_of_nonneg_left hr_err (by positivity)))
        (by positivity)
    refine h1.trans ?_
    interval_cases p <;> norm_num [Nat.factorial]
  have htarget_eq : aExact * phExact * ((((rExact : ℝ) : ℂ) * I)^p / (Nat.factorial p : ℂ)) =
      (aExact * phExact * I^p) * (((rExact^p / (Nat.factorial p : ℝ) : ℝ) : ℂ)) := by
    rw [mul_pow]; push_cast; ring
  rw [htarget_eq]
  have hsplit : value (moment originNum centerNum amp w p) -
      (aExact * phExact * I^p) * (((rExact^p / (Nat.factorial p : ℝ) : ℝ) : ℂ)) =
      (value (moment originNum centerNum amp w p) -
        value zP * (((residual w)^p / (Nat.factorial p : ℝ) : ℝ) : ℂ)) +
      value zP * (((((residual w)^p / (Nat.factorial p : ℝ) - rExact^p / (Nat.factorial p : ℝ)) : ℝ) : ℂ)) +
      (value zP - aExact * phExact * I^p) * (((rExact^p / (Nat.factorial p : ℝ) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hsplit]
  have t2 : ‖value zP * (((((residual w)^p / (Nat.factorial p : ℝ) - rExact^p / (Nat.factorial p : ℝ)) : ℝ) : ℂ))‖ ≤
      (1 / 3) * (1 / 10^10) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hzP_norm hrpow_err (abs_nonneg _) (by norm_num)
  have t3 : ‖(value zP - aExact * phExact * I^p) * (((rExact^p / (Nat.factorial p : ℝ) : ℝ) : ℂ))‖ ≤
      (19 / 10^11) * 6 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < Nat.factorial p)]
    exact mul_le_mul hzP_err (residual_pow_bound hrE_abs hp) (by positivity) (by norm_num)
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hround t2)) t3)).trans ?_
  norm_num [scale]

#print axioms ampPoly_error
#print axioms phaseApprox_error
#print axioms residual_error
#print axioms moment_error

end MertensFullGrid.LeftCoeff
