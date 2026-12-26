import CoeffBasics
import MiddleBand

namespace MertensFullGrid.Coeff

open Complex MertensAdaptive MertensKernel.Phase
open scoped BigOperators

set_option maxHeartbeats 2000000

noncomputable def value (z : Pair) : ℂ :=
  Fixed.value scale ⟨z.1,z.2⟩

noncomputable def gamma (w : ℕ) : ℝ := (gammaCode w : ℝ)/(denominator : ℝ)
noncomputable def residual (w : ℕ) : ℝ := (residualNum w : ℝ)/(scale : ℝ)
noncomputable def reduced (w : ℕ) : ℝ := (phaseNum w : ℝ)/(scale : ℝ)

private theorem scale_pos : (0:ℝ) < scale := by norm_num [scale]
private theorem scale_ne : (scale : ℝ) ≠ 0 := scale_pos.ne'

@[simp] theorem add_value (a b : Pair) : value (add a b) = value a + value b := by
  apply Complex.ext <;> simp [value, Fixed.value, add, add_div]

@[simp] theorem zero_value : value (0,0) = 0 := by
  apply Complex.ext <;> simp [value, Fixed.value]

private theorem positive_factorial (j : ℕ) : factorial j = Nat.factorial j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [factorial, Nat.factorial_succ, ih]

private theorem intDiv_error (a : ℤ) (b : ℕ) (hb : 0 < b) :
    |(a : ℝ)/(b : ℝ) - ((a/(b : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hbi : (0 : ℤ) < b := by exact_mod_cast hb
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb
  have he := Int.emod_add_mul_ediv a (b : ℤ)
  have hc : ((a % (b : ℤ) : ℤ) : ℝ) + (b : ℝ)*((a/(b : ℤ) : ℤ) : ℝ) = a := by
    exact_mod_cast he
  have hmod₀ : (0 : ℝ) ≤ ((a % (b : ℤ) : ℤ) : ℝ) :=
    by exact_mod_cast Int.emod_nonneg a hbi.ne'
  have hmod₁ : ((a % (b : ℤ) : ℤ) : ℝ) ≤ b :=
    by exact_mod_cast (Int.emod_lt_of_pos a hbi).le
  have hr : (a : ℝ)/(b : ℝ) - ((a/(b : ℤ) : ℤ) : ℝ) =
      ((a % (b : ℤ) : ℤ) : ℝ)/(b : ℝ) := by
    apply (eq_div_iff hbr.ne').2
    field_simp
    linarith only [hc]
  rw [hr, abs_of_nonneg (div_nonneg hmod₀ hbr.le), div_le_one hbr]
  exact hmod₁

private theorem intDiv_scaled (a : ℤ) (b : ℕ) (hb : 0 < b) :
    |(a : ℝ)/(b : ℝ)/(scale : ℝ) - ((a/(b : ℤ) : ℤ) : ℝ)/(scale : ℝ)| ≤ 1/(scale : ℝ) := by
  rw [← sub_div, abs_div, abs_of_pos scale_pos]
  exact div_le_div_of_nonneg_right (intDiv_error a b hb) scale_pos.le

private theorem phase_quarter (n : ℕ) : unitPhase ((n : ℝ)*Real.pi/2) = I^n := by
  rw [mul_div_assoc]
  unfold unitPhase
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

private theorem i_pow_four : I^4 = 1 := by
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]
  norm_num

theorem rotate_value (n : ℕ) (z : Pair) : value (rotate n z) = value z * I^n := by
  have hpow : I^n = I^(n%4) := by
    conv_lhs => rw [← Nat.mod_add_div n 4]
    rw [pow_add, pow_mul, i_pow_four, one_pow, mul_one]
  rw [hpow]
  unfold rotate
  generalize h : n%4 = j
  have hj : j < 4 := h ▸ Nat.mod_lt n (by decide)
  interval_cases j
  · simp
  · apply Complex.ext <;> simp [value, Fixed.value, Complex.mul_re, Complex.mul_im, neg_div]
  · rw [Complex.I_sq, mul_neg, mul_one]
    apply Complex.ext <;> simp [value, Fixed.value, neg_div]
  · rw [show (3 : ℕ) = 2+1 by decide, pow_succ, Complex.I_sq]
    apply Complex.ext <;> simp [value, Fixed.value, Complex.mul_re, Complex.mul_im, neg_div]

private theorem value_fold (rows : List Nat) (f : ℕ → Pair) (a : Pair) :
    value (rows.foldl (fun acc j => add acc (f j)) a) =
      value a + (rows.map (value ∘ f)).sum := by
  induction rows generalizing a with
  | nil => simp
  | cons j js ih => simp [ih, add_assoc]

private theorem phaseTerm_error (x : ℤ) (j : ℕ) :
    ‖(((x : ℝ)/(scale : ℝ) : ℝ) : ℂ)^j * I^j / (j.factorial : ℂ) -
      value (phaseTerm x j)‖ ≤ 1/(scale : ℝ) := by
  unfold phaseTerm
  rw [rotate_value]
  let d := scale^j * factorial j
  have hd : 0 < d := by simp [d, positive_factorial]; positivity
  let b : ℝ := (x : ℝ)/(scale : ℝ)
  let A : ℝ := b^j/(j.factorial : ℝ)
  have hv : Complex.ofReal A * I^j = (b : ℂ)^j * I^j / (j.factorial : ℂ) := by
    change Complex.ofReal (b^j/(j.factorial : ℝ)) * I^j = _
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    ring
  change ‖(b : ℂ)^j * I^j / (j.factorial : ℂ) - _‖ ≤ _
  rw [← hv, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  have he : A = ((x^j * (scale : ℤ) : ℤ) : ℝ)/(d : ℝ)/(scale : ℝ) := by
    simp only [A, b, d, positive_factorial, div_pow, Nat.cast_mul, Nat.cast_pow, Int.cast_pow,
      Int.cast_mul, Int.cast_natCast]
    field_simp [scale_ne, Nat.factorial_ne_zero]
  rw [he]
  let a := x^j*(scale : ℤ)
  have hcast : (d : ℤ) = (scale : ℤ)^j * factorial j := by simp [d]
  have hv' : value (x^j * (scale : ℤ) / ((scale : ℤ)^j * factorial j), 0) =
      Complex.ofReal (((a/(d : ℤ) : ℤ) : ℝ)/(scale : ℝ)) := by
    rw [hcast]
    apply Complex.ext <;> simp [value, Fixed.value, a, -Complex.ofReal_div]
  rw [hv', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact intDiv_scaled a d hd

private theorem sum_list_range {A : Type*} [AddCommMonoid A] (f : ℕ → A) (n : ℕ) :
    (List.map f (List.range n)).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem phase_poly_error (w : ℕ) :
    ‖phaseTaylor 12 (reduced w) * I^(turns w) - value (phaseApprox w)‖ ≤
      12/(scale : ℝ) := by
  unfold phaseApprox
  rw [rotate_value, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one,
    value_fold, zero_value, zero_add]
  rw [sum_list_range]
  unfold phaseTaylor
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range 12, 1/(scale : ℝ) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      simpa only [mul_pow, reduced, Function.comp_apply] using phaseTerm_error (phaseNum w) j
    _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]

theorem halfPi_approx :
    |Real.pi/2 - (halfPiNum : ℝ)/(scale : ℝ)| ≤ 1/10^18 := by
  have h₁ := fftPiLo_le
  have h₂ := le_fftPiHi
  norm_num [fftPiLo, fftPiHi] at h₁ h₂
  rw [abs_le]
  norm_num [halfPiNum, scale]
  constructor <;> linarith only [h₁, h₂]

theorem origin_approx :
    |gridOrigin - (originNum : ℝ)/(scale : ℝ)| ≤ 1.0001e-8 := by
  have hc : |anchorLogCenter + (1:ℚ)/262144 + 1/2 -
      (originNum : ℚ)/(scale : ℚ)| ≤ (1:ℚ)/10^12 := by decide +kernel
  have hcr : |(anchorLogCenter : ℝ) + 1/262144 + 1/2 -
      (originNum : ℝ)/(scale : ℝ)| ≤ 1/10^12 := by
    have hh := (Rat.cast_le (K := ℝ)).2 hc
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_abs, Rat.cast_pow,
      Rat.cast_natCast, Rat.cast_intCast, Rat.cast_ofNat, Rat.cast_one] using hh
  have hs : gridOrigin - (originNum : ℝ)/(scale : ℝ) =
      (Real.log 40000000000000-(anchorLogCenter : ℝ)) +
      ((anchorLogCenter : ℝ)+1/262144+1/2-(originNum : ℝ)/(scale : ℝ)) := by
    unfold gridOrigin
    ring
  rw [hs]
  exact (abs_add_le _ _).trans (by linarith only [anchorLogCenter_error, hcr])

private theorem round_phase (w : ℕ) :
    |gamma w * ((originNum : ℝ)/(scale : ℝ)) -
       ((((gammaCode w : ℤ)*originNum/(denominator : ℤ) : ℤ) : ℝ)/(scale : ℝ))| ≤
     1/(scale : ℝ) := by
  convert intDiv_scaled ((gammaCode w : ℤ)*originNum) denominator (by decide) using 1
  simp only [gamma, Int.cast_mul, Int.cast_natCast]
  ring

private theorem round_residual (w : ℕ) :
    |gamma w - ((((gammaCode w : ℤ)*(scale : ℤ)/(denominator : ℤ) : ℤ) : ℝ)/(scale : ℝ))| ≤
     1/(scale : ℝ) := by
  convert intDiv_scaled ((gammaCode w : ℤ)*(scale : ℤ)) denominator (by decide) using 1
  simp only [gamma, Int.cast_mul, Int.cast_natCast]
  field_simp [scale_ne]

private theorem row_facts {w : ℕ} (h : rowGuard w = true) :
    1 ≤ gamma w ∧ (bin w : ℝ) ≤ 16400 ∧ (turns w : ℝ) ≤ 2000000 ∧
      |reduced w| ≤ 1 ∧ |residual w| ≤ 1.570797 := by
  obtain ⟨hg, _, hm, hq, hphase, hres⟩ := of_decide_eq_true h
  have hg' : (denominator : ℝ) ≤ gammaCode w := by exact_mod_cast hg
  have hm' : (bin w : ℝ) ≤ 16400 := by exact_mod_cast hm.le
  have hq' : (turns w : ℝ) ≤ 2000000 := by exact_mod_cast hq.le
  refine ⟨?_, hm', hq', ?_, ?_⟩
  · unfold gamma
    exact (le_div_iff₀ (by norm_num [denominator])).2 (by simpa using hg')
  · unfold reduced
    rw [abs_div, abs_of_pos scale_pos, div_le_one scale_pos]
    have hcast := (Nat.cast_le (α := ℝ)).2 hphase
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hcast
  · have hmul := Nat.div_mul_le_self (1570797*scale) 1000000
    have hcast : |(residualNum w : ℝ)| * 1000000 ≤ 1570797*(scale : ℝ) := by
      have hcast' := (Nat.cast_le (α := ℝ)).2 ((Nat.mul_le_mul_right 1000000 hres).trans hmul)
      simpa only [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs, Nat.cast_ofNat] using hcast'
    unfold residual
    rw [abs_div, abs_of_pos scale_pos, div_le_iff₀ scale_pos]
    norm_num at hcast ⊢
    linarith only [hcast]

theorem residual_error {w : ℕ} (h : rowGuard w = true) :
    |gamma w - (bin w : ℝ)*Real.pi - residual w| ≤ 1/10^12 := by
  have hm := (row_facts h).2.1
  let g := (((gammaCode w : ℤ)*(scale : ℤ)/(denominator : ℤ) : ℤ) : ℝ)/(scale : ℝ)
  have he : residual w = g-(bin w : ℝ)*(2*((halfPiNum : ℝ)/(scale : ℝ))) := by
    simp only [residual, residualNum, g, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast, Int.cast_ofNat]
    ring
  rw [he, show gamma w - (bin w : ℝ)*Real.pi -
      (g-(bin w : ℝ)*(2*((halfPiNum : ℝ)/(scale : ℝ)))) =
      (gamma w-g) - (2*(bin w : ℝ))*(Real.pi/2-(halfPiNum : ℝ)/(scale : ℝ)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2*(bin w : ℝ) by positivity)]
  have hp := mul_le_mul (show (2*(bin w : ℝ)) ≤ 2*16400 by linarith only [hm])
    halfPi_approx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2*16400)
  have hf := round_residual w
  change |gamma w-g| ≤ _ at hf
  norm_num [scale] at hf
  linarith only [hp, hf]

theorem residual_bound {w : ℕ} (h : rowGuard w = true) :
    |gamma w - (bin w : ℝ)*Real.pi| ≤ 1.571 := by
  have hh := (abs_add_le (gamma w-(bin w : ℝ)*Real.pi-residual w) (residual w)).trans
    (add_le_add (residual_error h) (row_facts h).2.2.2.2)
  rw [sub_add_cancel] at hh
  exact hh.trans (by norm_num)

private theorem reduced_error {w : ℕ} (h : rowGuard w = true) :
    |gamma w * gridOrigin - ((bin w : ℝ)+(turns w : ℝ))*Real.pi/2 - reduced w| ≤
      1.01e-8 * gamma w := by
  obtain ⟨hg, hm, hq, _, _⟩ := row_facts h
  let g := ((((gammaCode w : ℤ)*originNum/(denominator : ℤ) : ℤ) : ℝ)/(scale : ℝ))
  have he : reduced w = g-((bin w : ℝ)+(turns w : ℝ))*((halfPiNum : ℝ)/(scale : ℝ)) := by
    simp only [reduced, phaseNum, g, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast]
    ring
  rw [he, show gamma w*gridOrigin-((bin w : ℝ)+(turns w : ℝ))*Real.pi/2 -
      (g-((bin w : ℝ)+(turns w : ℝ))*((halfPiNum : ℝ)/(scale : ℝ))) =
      (gamma w*(gridOrigin-(originNum : ℝ)/(scale : ℝ)) +
       (gamma w*((originNum : ℝ)/(scale : ℝ))-g)) -
      ((bin w : ℝ)+(turns w : ℝ))*(Real.pi/2-(halfPiNum : ℝ)/(scale : ℝ)) by ring]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add (abs_add_le
    (gamma w*(gridOrigin-(originNum : ℝ)/(scale : ℝ)))
    (gamma w*((originNum : ℝ)/(scale : ℝ))-g)) le_rfl).trans ?_
  simp only [abs_mul, abs_of_nonneg (show 0 ≤ gamma w by linarith only [hg]),
    abs_of_nonneg (show (0:ℝ) ≤ (bin w : ℝ)+(turns w : ℝ) by positivity)]
  have ha := mul_le_mul_of_nonneg_left origin_approx (show 0 ≤ gamma w by linarith only [hg])
  have hb := mul_le_mul (show (bin w : ℝ)+(turns w : ℝ) ≤ 2016400 by linarith only [hm, hq])
    halfPi_approx (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 2016400)
  have hf := round_phase w
  change |gamma w*((originNum : ℝ)/(scale : ℝ))-g| ≤ _ at hf
  norm_num [scale] at hf
  linarith only [hg, ha, hb, hf]

theorem phaseApprox_error {w : ℕ} (h : rowGuard w = true) :
    ‖unitPhase (gamma w*gridOrigin-(bin w : ℝ)*Real.pi/2) - value (phaseApprox w)‖ ≤
      3e-8 * gamma w := by
  let δ := gamma w*gridOrigin-((bin w : ℝ)+(turns w : ℝ))*Real.pi/2
  have he : unitPhase (gamma w*gridOrigin-(bin w : ℝ)*Real.pi/2) =
      unitPhase δ * I^(turns w) := by
    rw [← phase_quarter, ← unitPhase_add]
    unfold δ
    congr 1
    ring
  have he₁ : ‖unitPhase δ * I^(turns w) -
      unitPhase (reduced w) * I^(turns w)‖ ≤ 2*(1.01e-8*gamma w) := by
    rw [← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    exact (unitPhase_drift _ _).trans (mul_le_mul_of_nonneg_left (reduced_error h) (by norm_num))
  have he₂ : ‖unitPhase (reduced w) * I^(turns w) -
      phaseTaylor 12 (reduced w) * I^(turns w)‖ ≤ 3e-9 := by
    rw [← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    exact (unitPhase_taylor_error (d := 12) (R := 1) (by decide)
      (row_facts h).2.2.2.1 (by norm_num)).trans (by norm_num [taylorAllowance, Nat.factorial])
  rw [he]
  have ha := norm_sub_chain he₁ (norm_sub_chain he₂ (phase_poly_error w))
  have hg := (row_facts h).1
  refine ha.trans ?_
  norm_num [scale]
  linarith only [hg]

noncomputable def exactMoment (w p : ℕ) : ℂ :=
  shiftedMoment gamma (fun w => 2/gamma w) gridOrigin (1/2) bin p w

private theorem momentRounding {w : ℕ} (hg : 0 < gamma w) (p : ℕ) :
    ‖Complex.ofReal ((2/gamma w)*(residual w)^p/(p.factorial : ℝ)) *
        value (rotate p (phaseApprox w)) - value (moment w p)‖ ≤ 2/(scale : ℝ) := by
  let z := rotate p (phaseApprox w)
  let a : ℤ := 2*(denominator : ℤ)*(residualNum w)^p
  let d : ℕ := gammaCode w * scale^p * factorial p
  have hγ : 0 < gammaCode w := by
    unfold gamma at hg
    have hgd := (lt_div_iff₀ (show (0:ℝ) < denominator by norm_num [denominator])).1 hg
    exact_mod_cast (by simpa using hgd : (0:ℝ) < gammaCode w)
  have hd : 0 < d := by simp [d, positive_factorial, hγ, Nat.factorial_pos]
  have hdi : (d : ℤ) = gammaCode w * (scale : ℤ)^p * factorial p := by simp [d]
  have hdre : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hγr : (gammaCode w : ℝ) ≠ 0 := by exact_mod_cast hγ.ne'
  have ha : (2/gamma w)*(residual w)^p/(p.factorial : ℝ) = (a : ℝ)/(d : ℝ) := by
    simp only [a, d, gamma, residual, positive_factorial, Nat.cast_mul, Nat.cast_pow,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, div_pow]
    field_simp [hγr, scale_ne, Nat.factorial_ne_zero]
    <;> ring
  have hc (c : ℤ) :
      |(a : ℝ)/(d : ℝ)*((c : ℝ)/(scale : ℝ)) -
        ((c*a/(d : ℤ) : ℤ) : ℝ)/(scale : ℝ)| ≤ 1/(scale : ℝ) := by
    have h := intDiv_scaled (c*a) d hd
    rw [Int.cast_mul] at h
    convert h using 1
    ring
  have hm : moment w p = (z.1*a/(d : ℤ), z.2*a/(d : ℤ)) := by
    rw [hdi]
    rfl
  rw [ha, hm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero, value, Fixed.value]
  exact (add_le_add (hc z.1) (hc z.2)).trans (by ring_nf; rfl)

/-- Each polynomial input row encloses the exact coefficient of its rational midpoint. -/
theorem moment_error {w p : ℕ} (h : rowGuard w = true) (hp : p < 7) :
    ‖exactMoment w p - value (moment w p)‖ ≤ 3e-7 := by
  let g := gamma w
  let r := gamma w-(bin w : ℝ)*Real.pi
  let r₀ := residual w
  let a := 2/g*r^p/(p.factorial : ℝ)
  let a₀ := 2/g*r₀^p/(p.factorial : ℝ)
  let U := unitPhase (g*gridOrigin-(bin w : ℝ)*Real.pi/2)*I^p
  let V := value (rotate p (phaseApprox w))
  have hg₁ : 1 ≤ g := (row_facts h).1
  have hg : 0 < g := by linarith only [hg₁]
  have hr : |r| ≤ 2 := (residual_bound h).trans (by norm_num)
  have hr₀ : |r₀| ≤ 1.6 := (row_facts h).2.2.2.2.trans (by norm_num)
  have hmax : max |r| |r₀| ≤ 2 := max_le hr (hr₀.trans (by norm_num))
  have hp₀ : (p : ℝ) ≤ 6 := by exact_mod_cast (show p ≤ 6 by omega)
  have hpw : (max |r| |r₀|)^(p-1) ≤ (2 : ℝ)^5 :=
    (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) hmax _).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hdiff : |r^p-r₀^p| ≤ 192/10^12 := by
    refine (abs_pow_sub_pow_le (a := r) (b := r₀) (n := p)).trans ?_
    calc
      _ ≤ (1/10^12: ℝ)*6*2^5 :=
        mul_le_mul (mul_le_mul (residual_error h) hp₀ (Nat.cast_nonneg _) (by norm_num))
          hpw (by positivity) (by positivity)
      _ = _ := by norm_num
  have hfac : (1:ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_pos p
  have ha : |a-a₀| ≤ 1e-9 := by
    have he : a-a₀ = (2/g)/(p.factorial : ℝ) * (r^p-r₀^p) := by unfold a a₀; ring
    rw [he, abs_mul, abs_of_nonneg (by positivity)]
    have hcoeff : (2/g)/(p.factorial : ℝ) ≤ 2 := calc
      _ ≤ (2/g)/1 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hfac
      _ ≤ 2 := by
        rw [div_one, div_le_iff₀ hg]
        linarith only [hg₁]
    exact (mul_le_mul hcoeff hdiff (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpow : |r₀|^p/(p.factorial : ℝ) ≤ 2 := by
    have hz := pow_le_pow_left₀ (abs_nonneg _) hr₀ p
    apply (div_le_iff₀ (by positivity)).2
    refine hz.trans ?_
    interval_cases p <;> norm_num [Nat.factorial]
  have ha₀ : |a₀| ≤ 4/g := by
    unfold a₀
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2/g), abs_pow,
      abs_of_nonneg (by positivity : (0:ℝ) ≤ p.factorial), mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring)
  have hU : ‖U‖ = 1 := by simp [U, norm_pow]
  have hV : ‖U-V‖ ≤ 3e-8*g := by
    unfold U V
    rw [rotate_value, ← sub_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
    exact phaseApprox_error h
  have hex : exactMoment w p = Complex.ofReal a * U := by
    unfold exactMoment shiftedMoment taylorMoment U a r g
    rw [show gamma w*gridOrigin-(bin w : ℝ)*Real.pi/2 = gamma w*gridOrigin +
      (-(bin w : ℝ)*Real.pi*(1/2)) by ring, unitPhase_add, mul_pow]
    push_cast
    ring
  have hcompare : ‖Complex.ofReal a*U - Complex.ofReal a₀*V‖ ≤ 1e-9 + 12e-8 := by
    rw [show Complex.ofReal a*U - Complex.ofReal a₀*V =
      Complex.ofReal (a-a₀)*U + Complex.ofReal a₀*(U-V) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (Complex.ofReal (a-a₀)) U, norm_mul (Complex.ofReal a₀) (U-V),
      hU, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hh := mul_le_mul ha₀ hV (norm_nonneg _) (show 0 ≤ 4/g by positivity)
    have hh' : (4/g)*(3e-8*g) = 12e-8 := by field_simp [hg.ne']; ring
    exact add_le_add ha (hh.trans_eq hh')
  rw [hex]
  refine (norm_sub_chain hcompare (momentRounding hg p)).trans ?_
  norm_num [scale]

#print axioms rotate_value
#print axioms phase_poly_error
#print axioms phaseApprox_error
#print axioms residual_bound
#print axioms moment_error

end MertensFullGrid.Coeff
