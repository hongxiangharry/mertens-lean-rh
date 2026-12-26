import MertensFourierTaylor

namespace MertensAdaptive

open Complex

/-- Two numerators at a common positive integer denominator. -/
structure Fixed where
  re : ℤ
  im : ℤ
  deriving Inhabited, Repr, DecidableEq

namespace Fixed

noncomputable def value (scale : ℕ) (a : Fixed) : ℂ :=
  ⟨(a.re : ℝ) / scale, (a.im : ℝ) / scale⟩

def add (a b : Fixed) : Fixed := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : Fixed) : Fixed := ⟨a.re - b.re, a.im - b.im⟩

def mul (scale : ℕ) (a b : Fixed) : Fixed :=
  ⟨(a.re * b.re - a.im * b.im) / scale,
    (a.re * b.im + a.im * b.re) / scale⟩

@[simp] theorem value_add (scale : ℕ) (a b : Fixed) :
    value scale (a.add b) = value scale a + value scale b := by
  apply Complex.ext <;> simp [value, add, add_div]

@[simp] theorem value_sub (scale : ℕ) (a b : Fixed) :
    value scale (a.sub b) = value scale a - value scale b := by
  apply Complex.ext <;> simp [value, sub, sub_div]

private theorem floor_error (s : ℕ) (hs : 0 < s) (a : ℤ) :
    |(a : ℝ) / (s : ℝ)^2 - ((a / (s : ℤ) : ℤ) : ℝ) / s| ≤ 1 / s := by
  have hsi : (0 : ℤ) < s := by exact_mod_cast hs
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have ha : ((a % (s : ℤ) : ℤ) : ℝ) + (s : ℝ) * ((a / (s : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast Int.emod_add_mul_ediv a s
  have hlo : (0 : ℝ) ≤ ((a % (s : ℤ) : ℤ) : ℝ) := by exact_mod_cast Int.emod_nonneg a hsi.ne'
  have hhi : ((a % (s : ℤ) : ℤ) : ℝ) < (s : ℝ) := by exact_mod_cast Int.emod_lt_of_pos a hsi
  have he : (a : ℝ) / (s : ℝ)^2 - ((a / (s : ℤ) : ℤ) : ℝ) / s =
      ((a % (s : ℤ) : ℤ) : ℝ) / (s : ℝ)^2 := by
    field_simp
    linarith only [ha]
  rw [he, abs_of_nonneg (div_nonneg hlo (sq_nonneg _))]
  calc
    _ ≤ (s : ℝ) / (s : ℝ)^2 := div_le_div_of_nonneg_right hhi.le (sq_nonneg _)
    _ = _ := by field_simp

/-- The two Euclidean divisions in fixed-point multiplication contribute at most
two ulps to the complex norm. -/
theorem value_mul_error {s : ℕ} (hs : 0 < s) (a b : Fixed) :
    ‖value s a * value s b - value s (a.mul s b)‖ ≤ 2 / (s : ℝ) := by
  have hsr : (0 : ℝ) < s := by exact_mod_cast hs
  have hre : (value s a * value s b - value s (a.mul s b)).re =
      ((a.re * b.re - a.im * b.im : ℤ) : ℝ) / (s : ℝ)^2 -
        (((a.re * b.re - a.im * b.im) / (s : ℤ) : ℤ) : ℝ) / s := by
    simp only [value, mul, Complex.sub_re, Complex.mul_re, Int.cast_sub, Int.cast_mul]
    field_simp
  have him : (value s a * value s b - value s (a.mul s b)).im =
      ((a.re * b.im + a.im * b.re : ℤ) : ℝ) / (s : ℝ)^2 -
        (((a.re * b.im + a.im * b.re) / (s : ℤ) : ℤ) : ℝ) / s := by
    simp only [value, mul, Complex.sub_im, Complex.mul_im, Int.cast_add, Int.cast_mul]
    field_simp
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [hre, him]
  refine (add_le_add (floor_error s hs _) (floor_error s hs _)).trans_eq ?_
  ring

end Fixed

#print axioms Fixed.value_mul_error

end MertensAdaptive
