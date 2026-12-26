import SpectralGrid

namespace MertensFullGrid

open MertensKernel.Phase MertensAdaptive
open scoped BigOperators

private theorem sum_range_rectangle {M : Type*} [AddCommMonoid M]
    (a b : ℕ) (f : ℕ → M) :
    (∑ j ∈ Finset.range (a*b), f j) =
      ∑ x ∈ Finset.range a, ∑ y ∈ Finset.range b, f (x+a*y) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun _ _ => by rw [Nat.add_comm])

/-- Two-factor Cooley–Tukey decomposition. Input index `x+a*y`,
output index `j+b*i`. In particular 262144 = 512 * 512 can be
treated as two passes of separate 512-point transforms. -/
theorem factorDFT (a b : ℕ) (w : ℂ) (f : ℕ → ℂ) (i j : ℕ)
    (hw : w^(a*b) = 1) :
    radixDFT (a*b) w f (j+b*i) =
      radixDFT a (w^b)
        (fun x => w^(x*j) *
          radixDFT b (w^a) (fun y => f (x+a*y)) j) i := by
  unfold radixDFT
  rw [sum_range_rectangle]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  dsimp only
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [show (x+a*y)*(j+b*i) = x*j + b*(x*i) + a*(y*j) + (a*b)*(y*i) by ring,
    pow_add, pow_mul w (a*b), hw, one_pow, mul_one, pow_add, pow_add,
    pow_mul w b (x*i), pow_mul w a (y*j)]
  ring

private theorem root_factor (p q : ℕ) :
    root (p+q)^(2^p : ℕ) = root q := by
  unfold root unitPhase
  rw [← Complex.exp_nat_mul, ← Complex.ofReal_natCast, ← mul_assoc,
    ← Complex.ofReal_mul]
  congr 2
  push_cast
  rw [pow_add]
  field_simp

theorem radixFactor (p q : ℕ) (f : ℕ → ℂ) (i j : ℕ) :
    radixDFT (2^(p+q)) (root (p+q)) f (j+2^q*i) =
      radixDFT (2^p) (root p)
        (fun x => root (p+q)^(x*j) *
          radixDFT (2^q) (root q) (fun y => f (x+2^p*y)) j) i := by
  have hw : root (p+q)^(2^p*2^q) = 1 := by rw [← pow_add]; exact root_period _
  have r₂ : root (p+q)^(2^q : ℕ) = root p := by rw [Nat.add_comm p q]; exact root_factor q p
  simpa only [root_factor, r₂, pow_add] using factorDFT (2^p) (2^q) (root (p+q)) f i j hw

/-- The regularly spaced outputs amount to a single transform of
the exact sums of input coefficients over congruence classes. -/
theorem strideDFT (p q : ℕ) (f : ℕ → ℂ) (i : ℕ) :
    radixDFT (2^(p+q)) (root (p+q)) f (2^q*i) =
      radixDFT (2^p) (root p)
        (fun x => ∑ y ∈ Finset.range (2^q), f (x+2^p*y)) i := by
  simpa only [zero_add, mul_zero, pow_zero, one_mul, mul_one, radixDFT] using
    radixFactor p q f i 0

/-- A single rounded cross-factor multiplication adds only two ulps
in addition to the checked errors of the column and the phase. -/
theorem cross_error {s : ℕ} (hs : 0 < s) {w x : ℂ} (W X : Fixed)
    {e g : ℝ} (hwu : ‖w‖ = 1)
    (hx : ‖x-X.value s‖ ≤ e) (hw : ‖w-W.value s‖ ≤ g) :
    ‖w*x-(W.mul s X).value s‖ ≤ e+g*‖X.value s‖+2/(s : ℝ) := by
  have hm : ‖w*x-W.value s*X.value s‖ ≤ e+g*‖X.value s‖ := by
    rw [show w*x-W.value s*X.value s =
        w*(x-X.value s)+(w-W.value s)*X.value s by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hwu, one_mul]
    exact add_le_add hx (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  have h := norm_add_le (w*x-W.value s*X.value s)
    (W.value s*X.value s-(W.mul s X).value s)
  rw [show (w*x-W.value s*X.value s)+(W.value s*X.value s-(W.mul s X).value s) =
    w*x-(W.mul s X).value s by ring] at h
  exact h.trans (add_le_add hm (Fixed.value_mul_error hs W X))

#print axioms factorDFT
#print axioms radixFactor
#print axioms strideDFT
#print axioms cross_error

end MertensFullGrid
