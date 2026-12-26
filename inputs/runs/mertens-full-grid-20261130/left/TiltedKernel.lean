import Mathlib

/-! An asymmetric compact weight for a backward moving average and a bound
that retains cancellation between coefficients of the same endpoint. -/

namespace MertensFullGrid.TiltedKernel

open Complex MeasureTheory

noncomputable def weight (v : ℝ) : ℝ := 12*v*(1-v)^2

theorem weight_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ weight v := by
  unfold weight
  positivity

theorem weight_mass : (∫ v : ℝ in (0 : ℝ)..1, weight v) = 1 := by
  let F : ℝ → ℝ := fun v => 6*v^2 - 8*v^3 + 3*v^4
  have h (v : ℝ) : HasDerivAt F (weight v) v := by
    convert (((hasDerivAt_pow 2 v).const_mul 6).sub
      ((hasDerivAt_pow 3 v).const_mul 8)).add ((hasDerivAt_pow 4 v).const_mul 3) using 1
    unfold weight
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    (show IntervalIntegrable weight volume 0 1 from
      (by unfold weight; fun_prop : Continuous weight).intervalIntegrable _ _)]
  norm_num [F]

theorem weight_first_moment : (∫ v : ℝ in (0 : ℝ)..1, v * weight v) = 2/5 := by
  let F : ℝ → ℝ := fun v => 4*v^3 - 6*v^4 + (12/5 : ℝ)*v^5
  have h (v : ℝ) : HasDerivAt F (v * weight v) v := by
    convert (((hasDerivAt_pow 3 v).const_mul 4).sub
      ((hasDerivAt_pow 4 v).const_mul 6)).add ((hasDerivAt_pow 5 v).const_mul (12/5)) using 1
    unfold weight
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => h v)
    (show IntervalIntegrable (fun v => v * weight v) volume 0 1 from
      (by unfold weight; fun_prop : Continuous (fun v : ℝ => v * weight v)).intervalIntegrable _ _)]
  norm_num [F]

/-- The bias of the backwards log-average is bounded by its exact first moment. -/
theorem main_loss (width : ℝ) :
    1 - (∫ v : ℝ in (0 : ℝ)..1, weight v * Real.exp (-width*v)) ≤ 2*width/5 := by
  have hc : ∀ b : ℝ → ℝ, Continuous b → IntervalIntegrable b volume 0 1 :=
    fun _ hf => hf.intervalIntegrable _ _
  have hw := hc _ (by unfold weight; fun_prop : Continuous weight)
  have hwe := hc _ (by unfold weight; fun_prop : Continuous (fun v => weight v * Real.exp (-width*v)))
  have hdiff := hw.sub hwe
  have hlin := hc _ (by unfold weight; fun_prop : Continuous (fun v => width*(v * weight v)))
  have h := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hdiff hlin
    (fun v hv => by
      have he := Real.add_one_le_exp (-width*v)
      have hpoint : 1 - Real.exp (-width*v) ≤ width*v := by linarith
      have hh := mul_le_mul_of_nonneg_left hpoint (weight_nonneg hv.1)
      convert hh using 1 <;> ring)
  rw [intervalIntegral.integral_sub hw hwe, weight_mass, intervalIntegral.integral_const_mul,
    weight_first_moment] at h
  linarith

theorem weight_average_le_endpoint {f : ℝ → ℝ} (hf : Monotone f) {x width : ℝ}
    (hx : 0 ≤ x) (hwidth : 0 ≤ width) :
    (∫ v : ℝ in (0 : ℝ)..1, weight v * f (x * Real.exp (-width*v))) ≤ f x := by
  have hanti : Antitone (fun v : ℝ => f (x * Real.exp (-width*v))) := by
    intro a b hab
    apply hf
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hx
    exact mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hwidth)
  have hw : Continuous weight := by unfold weight; fun_prop
  have hai := hanti.intervalIntegrable (μ := volume) (a := 0) (b := 1)
  have hI := hai.continuousOn_mul hw.continuousOn
  have hI' := (show Continuous (fun v => weight v * f x) from by fun_prop).intervalIntegrable
    (μ := volume) 0 1
  have h := intervalIntegral.integral_mono_on (zero_le_one : (0 : ℝ) ≤ 1) hI hI' (fun v hv => by
    have h := hanti hv.1
    simp only [mul_zero, Real.exp_zero, mul_one] at h
    exact mul_le_mul_of_nonneg_left h (weight_nonneg hv.1))
  rw [intervalIntegral.integral_mul_const, weight_mass, one_mul] at h
  exact h

/-- Transfer any lower enclosure of the weighted integral back to the right
endpoint of the original monotone function. -/
theorem deficit_of_average {f : ℝ → ℝ} (hf : Monotone f) {x width error : ℝ}
    (hx : 0 ≤ x) (hwidth : 0 ≤ width)
    (havg : x*(∫ v : ℝ in (0 : ℝ)..1, weight v * Real.exp (-width*v)) - error ≤
      ∫ v : ℝ in (0 : ℝ)..1, weight v * f (x * Real.exp (-width*v))) :
    x - f x ≤ (2*width/5)*x + error := by
  have hend := havg.trans (weight_average_le_endpoint hf hx hwidth)
  have hmain := mul_le_mul_of_nonneg_right (main_loss width) hx
  nlinarith only [hend,hmain]

/-- Both the permitted deficit and the averaging bias involve the same `x`.
Combining their coefficients before bounding the square root uses only a lower
endpoint when the effective coefficient is nonnegative. -/
theorem budget_of_common_x {f : ℝ → ℝ} (hf : Monotone f)
    {x width lowRoot wave remainder target allowance : ℝ}
    (hx : 0 < x) (hwidth : 0 ≤ width) (hroot : 0 < lowRoot)
    (hroot_sq : lowRoot^2 ≤ x) (hrem : 0 ≤ remainder)
    (hslope : 2*width/5 ≤ target)
    (havg : x*(∫ v : ℝ in (0 : ℝ)..1, weight v * Real.exp (-width*v)) -
        (Real.sqrt x * wave + remainder) ≤
      ∫ v : ℝ in (0 : ℝ)..1, weight v * f (x * Real.exp (-width*v)))
    (hbudget : wave + remainder/lowRoot ≤ (target - 2*width/5)*lowRoot + allowance) :
    x-f x ≤ target*x + allowance*Real.sqrt x := by
  have hsqrt := Real.sqrt_pos_of_pos hx
  have hroot_le : lowRoot ≤ Real.sqrt x := (Real.le_sqrt hroot.le hx.le).2 hroot_sq
  have hs := (div_le_div_of_nonneg_left hrem hroot hroot_le)
  have hd := deficit_of_average hf hx.le hwidth havg
  have hz : x/Real.sqrt x = Real.sqrt x :=
    (div_eq_iff hsqrt.ne').2 (by nlinarith only [Real.sq_sqrt hx.le])
  have hw : (2*width/5*x + (Real.sqrt x*wave + remainder)) / Real.sqrt x =
      (2*width/5)*Real.sqrt x+wave+remainder/Real.sqrt x := by
    rw [add_div, add_div, mul_div_assoc, hz, mul_comm (Real.sqrt x) wave,
      mul_div_cancel_right₀ _ hsqrt.ne']
    ring
  apply (div_le_div_iff_of_pos_right hsqrt).1
  have ha := div_le_div_of_nonneg_right hd hsqrt.le
  rw [hw] at ha
  rw [add_div, mul_div_assoc, hz, mul_div_cancel_right₀ _ hsqrt.ne']
  have hplus := mul_le_mul_of_nonneg_left hroot_le (sub_nonneg.mpr hslope)
  linarith only [hbudget, hplus, ha, hs]

noncomputable def primitive (a : ℂ) (v : ℝ) : ℂ :=
  -(12 * Complex.exp (-a*v) *
      (((v : ℂ)*(1-v)^2)*a^3 + (1-4*(v : ℂ)+3*(v : ℂ)^2)*a^2 +
        (-4+6*(v : ℂ))*a + 6)) / a^4

private theorem hasDerivAt_primitive (a : ℂ) (ha : a ≠ 0) (v : ℝ) :
    HasDerivAt (primitive a) ((weight v : ℂ)*Complex.exp (-a*v)) v := by
  have hv := (hasDerivAt_id' v).ofReal_comp
  have hA := ((hv.mul (((hasDerivAt_const v (1 : ℂ)).sub hv).pow 2)).mul_const (a^3))
  have hB := (((hasDerivAt_const v (1 : ℂ)).sub (hv.const_mul (4 : ℂ))).add
    ((hv.pow 2).const_mul (3 : ℂ))).mul_const (a^2)
  have hC := ((hasDerivAt_const v (-4 : ℂ)).add (hv.const_mul (6 : ℂ))).mul_const a
  have hQ := ((hA.add hB).add hC).add_const 6
  have hE := (hv.const_mul (-a)).cexp.const_mul (12 : ℂ)
  convert ((hE.mul hQ).neg).div_const (a^4) using 1
  · rfl
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Complex.ofReal_one, weight,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    field_simp
    ring

theorem transform (a : ℂ) (ha : a ≠ 0) :
    (∫ v : ℝ in (0 : ℝ)..1, ((weight v : ℝ) : ℂ)*Complex.exp (-a*v)) =
      12*((a^2-4*a+6)-(2*a+6)*Complex.exp (-a))/a^4 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => hasDerivAt_primitive a ha v)
    ((by unfold weight; fun_prop : Continuous
      (fun v : ℝ => (weight v : ℂ)*Complex.exp (-a*v))).intervalIntegrable _ _)]
  simp [primitive]
  ring

private theorem norm_head_sq (a : ℂ) :
    ‖a^2-4*a+6‖^2 = (‖a‖^2)^2 + (4-8*a.re)*‖a‖^2 + 24*a.re^2-48*a.re+36 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im]
  ring

private theorem norm_head (a : ℂ) (ha : 0 ≤ a.re) (hb : a.re ≤ 1/6) (hs : 4 ≤ ‖a‖) :
    ‖a^2-4*a+6‖ ≤ ‖a‖^2+3 := by
  have h₂ : 16 ≤ ‖a‖^2 := (by norm_num : (16 : ℝ) = 4^2).le.trans
    (pow_le_pow_left₀ (by norm_num) hs 2)
  have h₀ := mul_nonneg ha (show 0 ≤ 2-a.re by linarith)
  have h₁ := mul_nonneg ha (sq_nonneg ‖a‖)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_head_sq]
  nlinarith only [h₀, h₁, h₂]

private theorem norm_end (a : ℂ) (hb : a.re ≤ 1/6) (hs : 0 < ‖a‖) :
    ‖a+3‖ ≤ ‖a‖+5/‖a‖ := by
  have he : ‖a+(3 : ℂ)‖^2 = ‖a‖^2 + 6*a.re + 9 := by
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
    ring
  have hc : ‖a‖ * (5/‖a‖) = 5 := by field_simp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [he]
  nlinarith only [hb, hc, sq_nonneg (5/‖a‖)]

/-- Grouping the endpoint terms before bounding their norms sharpens the tail. -/
theorem transform_tail (a : ℂ) (hRe : 0 ≤ a.re) (hRe' : a.re ≤ 1/6) (hs : 4 ≤ ‖a‖) :
    ‖∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ)*Complex.exp (-a*v)‖ ≤
      12/‖a‖^2 + 24/‖a‖^3 + 36/‖a‖^4 + 120/‖a‖^5 := by
  have hs₀ : 0 < ‖a‖ := (by norm_num : (0 : ℝ) < 4).trans_le hs
  have ha := norm_ne_zero_iff.mp hs₀.ne'
  rw [transform a ha]
  have hexp : ‖Complex.exp (-a)‖ ≤ 1 := by
    rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr hRe)
  have hend : ‖(2*a+6)*Complex.exp (-a)‖ ≤ 2*(‖a‖+5/‖a‖) := by
    rw [show (2*a+6 : ℂ) = 2*(a+3) by ring, norm_mul, norm_mul]
    norm_num
    calc
      _ ≤ 2*‖a+3‖*1 := by gcongr
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (norm_end a hRe' hs₀) (by norm_num : (0:ℝ) ≤ 2)
  calc
    _ = 12*‖(a^2-4*a+6)-(2*a+6)*Complex.exp (-a)‖/‖a‖^4 := by norm_num [norm_mul, norm_div]
    _ ≤ 12*((‖a‖^2+3)+2*(‖a‖+5/‖a‖))/‖a‖^4 := by
      gcongr
      exact (norm_sub_le _ _).trans (add_le_add (norm_head a hRe hRe' hs) hend)
    _ = _ := by field_simp [hs₀.ne']; ring

#print axioms weight_mass
#print axioms weight_first_moment
#print axioms main_loss
#print axioms deficit_of_average
#print axioms budget_of_common_x
#print axioms transform
#print axioms transform_tail

end MertensFullGrid.TiltedKernel
