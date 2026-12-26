import MertensFourierTaylor

/-! Positive-sign FFT twiddle enclosures with one computed seed per stage. -/

namespace MertensAdaptive

open MertensKernel.Phase Complex

def ratComplexOne : ComplexRat := ⟨1, 0⟩
def ratComplexI : ComplexRat := ⟨0, 1⟩
def ratComplexScale (a : ℚ) (z : ComplexRat) : ComplexRat := ⟨a*z.re, a*z.im⟩

@[simp] theorem ratComplex_one : ratComplexOne.toComplex = 1 := by
  apply Complex.ext <;> simp [ratComplexOne, ComplexRat.toComplex]

@[simp] theorem ratComplex_I : ratComplexI.toComplex = I := by
  apply Complex.ext <;> simp [ratComplexI, ComplexRat.toComplex]

theorem ratComplex_add (a b : ComplexRat) :
    (a.add b).toComplex = a.toComplex + b.toComplex := by
  apply Complex.ext <;> simp [ComplexRat.add, ComplexRat.toComplex]

theorem ratComplex_mul (a b : ComplexRat) :
    (a.mul b).toComplex = a.toComplex * b.toComplex := by
  apply Complex.ext <;> simp [ComplexRat.mul, ComplexRat.toComplex]

theorem ratComplex_scale (a : ℚ) (z : ComplexRat) :
    (ratComplexScale a z).toComplex = (a : ℂ) * z.toComplex := by
  apply Complex.ext <;> simp [ratComplexScale, ComplexRat.toComplex, Complex.mul_re, Complex.mul_im]

def ratComplexPow (z : ComplexRat) : ℕ → ComplexRat
  | 0 => ratComplexOne
  | n+1 => (ratComplexPow z n).mul z

theorem ratComplex_pow (z : ComplexRat) (n : ℕ) :
    (ratComplexPow z n).toComplex = z.toComplex^n := by
  induction n with
  | zero => simp [ratComplexPow]
  | succ n ih => rw [ratComplexPow, ratComplex_mul, ih, pow_succ]

def phaseTaylorRat (s : ℚ) : ℕ → ComplexRat
  | 0 => ⟨0, 0⟩
  | d+1 => (phaseTaylorRat s d).add
      (ratComplexScale (1 / (d.factorial : ℚ)) (ratComplexPow (ratComplexScale s ratComplexI) d))

theorem phaseTaylorRat_correct (s : ℚ) (d : ℕ) :
    (phaseTaylorRat s d).toComplex = phaseTaylor d (s : ℝ) := by
  induction d with
  | zero => apply Complex.ext <;> simp [phaseTaylorRat, phaseTaylor, ComplexRat.toComplex]
  | succ d ih =>
    rw [phaseTaylorRat, ratComplex_add, ih, ratComplex_scale, ratComplex_pow,
      ratComplex_scale, ratComplex_I]
    simp only [phaseTaylor, Finset.sum_range_succ, Complex.ofReal_ratCast]
    push_cast
    ring

theorem unitPhase_drift (a b : ℝ) : ‖unitPhase a - unitPhase b‖ ≤ 2 * |a-b| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [unitPhase, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, two_mul]
  exact add_le_add (Real.abs_cos_sub_cos_le a b) (Real.abs_sin_sub_sin_le a b)

theorem unitPhase_taylor_error {d : ℕ} (hd : 0 < d) {s R : ℝ}
    (hs : |s| ≤ R) (hR : R ≤ 1) :
    ‖unitPhase s - phaseTaylor d s‖ ≤ taylorAllowance d R := by
  have hnorm : ‖(s : ℂ) * I‖ ≤ R := by simpa [norm_mul, Real.norm_eq_abs] using hs
  refine (Complex.exp_bound (hnorm.trans hR) hd).trans ?_
  unfold taylorAllowance
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm _) (by positivity)

theorem norm_sub_chain {a b c : ℂ} {r s : ℝ}
    (h₁ : ‖a-b‖ ≤ r) (h₂ : ‖b-c‖ ≤ s) : ‖a-c‖ ≤ r+s := by
  have h := dist_triangle a b c
  simp only [dist_eq_norm] at h
  exact h.trans (add_le_add h₁ h₂)

/-- Numerator of the nearest fixed-point value, with ties rounded upward. -/
def roundNumerator (scale : ℕ) (a : ℚ) : ℤ := ⌊a * (scale : ℚ) + 1/2⌋

def roundComponent (scale : ℕ) (a : ℚ) : ℚ :=
  (roundNumerator scale a : ℚ) / (scale : ℚ)

def roundComplex (scale : ℕ) (z : ComplexRat) : ComplexRat :=
  ⟨roundComponent scale z.re, roundComponent scale z.im⟩

theorem roundComponent_error {scale : ℕ} (hs : 0 < scale) (a : ℚ) :
    |(a : ℝ) - (roundComponent scale a : ℝ)| ≤ 1 / (2 * (scale : ℝ)) := by
  let x : ℚ := a * (scale : ℚ) + 1/2
  have hlo := Int.floor_le x
  have hhi := Int.lt_floor_add_one x
  have hs' : 0 < (scale : ℚ) := by exact_mod_cast hs
  have hsc : 0 < 2 * (scale : ℚ) := by positivity
  have he : |a - roundComponent scale a| ≤ 1 / (2 * (scale : ℚ)) := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · unfold roundComponent roundNumerator
      change -(1 / (2 * (scale : ℚ))) ≤ a - (⌊x⌋ : ℚ) / (scale : ℚ)
      have hhalf : (1 / (2 * (scale : ℚ))) = (1/2) / (scale : ℚ) := by ring
      rw [hhalf, neg_div', le_sub_iff_add_le, ← add_div, div_le_iff₀ hs']
      dsimp [x] at hlo
      linarith only [hlo]
    · unfold roundComponent roundNumerator
      change a - (⌊x⌋ : ℚ) / (scale : ℚ) ≤ 1 / (2 * (scale : ℚ))
      have hhalf : (1 / (2 * (scale : ℚ))) = (1/2) / (scale : ℚ) := by ring
      rw [hhalf, sub_le_iff_le_add, ← add_div, le_div_iff₀ hs']
      dsimp [x] at hhi
      linarith only [hhi]
  have hc := (Rat.cast_le (K := ℝ)).mpr he
  push_cast at hc
  exact hc

theorem roundComplex_error {scale : ℕ} (hs : 0 < scale) (z : ComplexRat) :
    ‖z.toComplex - (roundComplex scale z).toComplex‖ ≤ 1 / (scale : ℝ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [roundComplex, ComplexRat.toComplex, Complex.sub_re, Complex.sub_im]
  calc
    _ ≤ 1 / (2 * (scale : ℝ)) + 1 / (2 * (scale : ℝ)) :=
      add_le_add (roundComponent_error hs z.re) (roundComponent_error hs z.im)
    _ = _ := by ring

abbrev fftPiLo : ℚ := 3.14159265358979323846
abbrev fftPiHi : ℚ := 3.14159265358979323847

theorem fftPiLo_le : (fftPiLo : ℝ) ≤ Real.pi := by
  convert Real.pi_gt_d20.le using 1

theorem le_fftPiHi : Real.pi ≤ (fftPiHi : ℝ) := by
  convert Real.pi_lt_d20.le using 1

/-- Rational input to the stage seed. The first two angles are represented exactly. -/
def twiddleSeedRat : ℕ → ComplexRat
  | 0 => ⟨-1, 0⟩
  | 1 => ratComplexI
  | n+2 => phaseTaylorRat (fftPiLo / (2 : ℚ)^(n+2)) 28

/-- The first two stages have exact seed numerators. Later seeds use a fixed polynomial. -/
def twiddleSeed (scale : ℕ) : ℕ → ComplexRat
  | 0 => ⟨-1, 0⟩
  | 1 => ratComplexI
  | n+2 => roundComplex scale (twiddleSeedRat (n+2))

theorem twiddleSeed_error {scale : ℕ} (hs : 0 < scale) (hcap : scale ≤ 2^60)
    (level : ℕ) : ‖unitPhase (Real.pi / (2 : ℝ)^level) -
      (twiddleSeed scale level).toComplex‖ ≤ 2 / (scale : ℝ) := by
  rcases level with _ | _ | n
  · have hExact : unitPhase Real.pi = (⟨-1, 0⟩ : ComplexRat).toComplex := by
      rw [unitPhase, Complex.exp_pi_mul_I]
      apply Complex.ext <;> simp [ComplexRat.toComplex]
    simp [hExact, twiddleSeed]
    positivity
  · have hExact : unitPhase (Real.pi / 2) = I := by
      simp [unitPhase, Complex.exp_pi_div_two_mul_I]
    simp [hExact, twiddleSeed]
    positivity
  · let q : ℚ := fftPiLo / (2 : ℚ)^(n+2)
    let p : ℝ := Real.pi / (2 : ℝ)^(n+2)
    have hD : (4 : ℝ) ≤ (2 : ℝ)^(n+2) := by
      rw [pow_add]
      have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := n)
      norm_num
      linarith
    have hDpos : 0 < (2 : ℝ)^(n+2) := by positivity
    have hqcast : (q : ℝ) = (fftPiLo : ℝ) / (2 : ℝ)^(n+2) := by simp [q]
    have hqpos : (0 : ℝ) ≤ (q : ℝ) := by rw [hqcast]; positivity
    have hq : |(q : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg hqpos, hqcast, div_le_iff₀ hDpos, one_mul]
      exact (show (fftPiLo : ℝ) ≤ 4 by norm_num).trans hD
    have hdelta : 0 ≤ Real.pi - (fftPiLo : ℝ) := sub_nonneg.mpr fftPiLo_le
    have hpi : Real.pi - (fftPiLo : ℝ) ≤ (1 : ℝ) / 10^20 := by
      have h := le_fftPiHi
      norm_num [fftPiHi, fftPiLo] at h ⊢
      linarith only [h]
    have hnear : |p-(q : ℝ)| ≤ (1 : ℝ) / 10^20 := by
      rw [hqcast, show p = Real.pi / (2 : ℝ)^(n+2) by rfl, ← sub_div, abs_div,
        abs_of_nonneg hdelta, abs_of_pos hDpos]
      exact (div_le_self hdelta (by linarith only [hD])).trans hpi
    have hphase := (unitPhase_drift p (q : ℝ)).trans
      (mul_le_mul_of_nonneg_left hnear (by norm_num : (0 : ℝ) ≤ 2))
    have htay := unitPhase_taylor_error (d := 28) (by norm_num) hq le_rfl
    have hr := roundComplex_error hs (phaseTaylorRat q 28)
    rw [phaseTaylorRat_correct] at hr
    have hbound : 2 * ((1 : ℝ) / 10^20) + taylorAllowance 28 1 ≤ 1 / (scale : ℝ) := by
      calc
        _ ≤ 1 / ((2 : ℝ)^60) := by norm_num [taylorAllowance, Nat.factorial]
        _ ≤ _ := one_div_le_one_div_of_le (by exact_mod_cast hs) (by exact_mod_cast hcap)
    change ‖unitPhase p - (roundComplex scale (phaseTaylorRat q 28)).toComplex‖ ≤ _
    refine (norm_sub_chain (norm_sub_chain hphase htay) hr).trans ?_
    calc
      _ ≤ 1 / (scale : ℝ) + 1 / (scale : ℝ) := add_le_add hbound le_rfl
      _ = _ := by ring

/-- Generate a stage's fixed-point powers by rounding each multiplication once. -/
def twiddleIter (scale : ℕ) (seed : ComplexRat) : ℕ → ComplexRat
  | 0 => ratComplexOne
  | j+1 => roundComplex scale (seed.mul (twiddleIter scale seed j))

/-- Error propagation for a rounded recurrence along powers of a unit complex number. -/
theorem unitPowers_error {w W : ℂ} (centers : ℕ → ℂ) {err rnd : ℝ}
    (hw : ‖w‖ = 1) (he : ‖w-W‖ ≤ err) (hr : 0 ≤ rnd) (hzero : centers 0 = 1)
    (hstep : ∀ j, ‖W * centers j - centers (j+1)‖ ≤ rnd) (j : ℕ)
    (hj : (j : ℝ) * (2*err + rnd) ≤ 1) :
    ‖w^j - centers j‖ ≤ (j : ℝ) * (2*err + rnd) := by
  let δ : ℝ := 2*err + rnd
  have he0 := (norm_nonneg _).trans he
  have hδ : 0 ≤ δ := by positivity
  change (j : ℝ) * δ ≤ 1 at hj
  change _ ≤ (j : ℝ) * δ
  induction j with
  | zero => simp [hzero]
  | succ j ih =>
    have hj' : (j : ℝ) * δ ≤ 1 := by
      refine (mul_le_mul_of_nonneg_right ?_ hδ).trans hj
      exact_mod_cast Nat.le_succ j
    have hprev := ih hj'
    have hz : ‖centers j‖ ≤ 2 := by
      have h := norm_add_le (centers j - w^j) (w^j)
      rw [sub_add_cancel, norm_sub_rev, norm_pow, hw, one_pow] at h
      linarith only [h, hprev, hj']
    have hp : ‖w^j*w - W*centers j‖ ≤ (j : ℝ)*δ + 2*err := by
      rw [show w^j*w - W*centers j =
          w*(w^j-centers j) + (w-W)*centers j by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, hw, one_mul]
      exact add_le_add hprev ((mul_le_mul he hz (norm_nonneg _) he0).trans_eq (mul_comm _ _))
    rw [pow_succ]
    refine (norm_sub_chain hp (hstep j)).trans ?_
    push_cast
    dsimp [δ]
    exact le_of_eq (by ring)

theorem twiddleIter_error {scale : ℕ} (hs : 0 < scale)
    {w : ℂ} {seed : ComplexRat} {err : ℝ} (hw : ‖w‖ = 1)
    (he : ‖w-seed.toComplex‖ ≤ err) (j : ℕ)
    (hj : (j : ℝ) * (2*err + 1/(scale : ℝ)) ≤ 1) :
    ‖w^j - (twiddleIter scale seed j).toComplex‖ ≤ (j : ℝ) * (2*err + 1/(scale : ℝ)) := by
  apply unitPowers_error (fun j => (twiddleIter scale seed j).toComplex) hw he
    (by positivity) (by simp [twiddleIter]) _ j hj
  intro j
  rw [twiddleIter, ← ratComplex_mul]
  exact roundComplex_error hs _

/-- One universal bound for any dyadic stage and any power in its valid range. -/
theorem dyadicTwiddle_error {scale : ℕ} (hs : 0 < scale) (hcap : scale ≤ 2^60)
    (level j : ℕ) (hj : (j : ℝ) * (5 / (scale : ℝ)) ≤ 1) :
    ‖(unitPhase (Real.pi / (2 : ℝ)^level))^j -
      (twiddleIter scale (twiddleSeed scale level) j).toComplex‖ ≤ (j : ℝ) * (5/(scale : ℝ)) := by
  have hδ : 2 * (2 / (scale : ℝ)) + 1 / (scale : ℝ) = 5 / (scale : ℝ) := by ring
  rw [← hδ] at hj ⊢
  exact twiddleIter_error hs (norm_unitPhase _) (twiddleSeed_error hs hcap level) j hj

#print axioms roundComplex_error
#print axioms twiddleSeed_error
#print axioms dyadicTwiddle_error

end MertensAdaptive
