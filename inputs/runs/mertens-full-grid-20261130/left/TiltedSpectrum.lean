import TiltedPrimitive
import TiltedTail

/-! Exchange the differentiated primitive with the normalized zero series. -/

namespace MertensFullGrid.TiltedKernel

open Complex MeasureTheory SchoenfeldRH ButheExactPrimitive

noncomputable def coefficientDeriv (z : XiZero) (t : ℝ) : ℂ :=
  ((analyticOrderNatAt riemannXi z.val : ℂ) / z.val) * (t : ℂ)^z.val

private theorem coefficient_hasDeriv (z : XiZero) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => coefficient s z) (coefficientDeriv z t) t := by
  have h0 := riemannXi_zero_ne_zero z.property
  have h1 : z.val+1 ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp at hr
    linarith only [(riemannXi_zero_re_mem z.property).1, hr]
  have h := (hasDerivAt_ofReal_cpow_const' (r := z.val) ht.ne'
    (show z.val ≠ -1 from fun hz => h1 (by rw [hz]; ring))).const_mul
    ((analyticOrderNatAt riemannXi z.val : ℂ) / z.val)
  convert h using 1
  · funext s
    unfold coefficient
    field_simp
  · rfl

private theorem cpow_path {x width : ℝ} (hx : 0 < x) (z : ℂ) (v : ℝ) :
    ((path x width v : ℝ) : ℂ)^z = (x : ℂ)^z * Complex.exp (-(width : ℂ)*z*v) := by
  have he : ((Real.exp (-width*v) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  unfold path
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (Real.exp_pos _).le,
    Complex.cpow_def_of_ne_zero he, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
  push_cast
  congr 1
  congr 1
  ring

private theorem tiltedTerm_eq_integral (hRH : RiemannHypothesis) {x width : ℝ}
    (hx : 0 < x) (hw : 0 < width) (z : XiZero) :
    (((Real.sqrt x : ℝ) : ℂ) * tiltedTerm width x z) =
      -(∫ t in path x width 1..x, (logWeightDeriv x width t : ℂ)*coefficient t z) := by
  have hsub : ∀ t ∈ Set.uIcc (path x width 1) x, 0 < t := by
    rw [Set.uIcc_of_le (path_one_le hx hw)]
    exact fun t ht => (path_one_pos hx).trans_le ht.1
  have hcont : Continuous (coefficientDeriv z) := by
    unfold coefficientDeriv
    exact (Complex.continuous_ofReal_cpow_const (riemannXi_zero_re_mem z.property).1).const_mul _
  rw [← show (∫ v : ℝ in (0 : ℝ)..1, weight v • coefficientDeriv z (path x width v)) =
      -(∫ t in path x width 1..x, (logWeightDeriv x width t : ℂ)*coefficient t z) from by
      simpa only [Complex.real_smul] using
        smooth_parts hx hw (fun t ht => coefficient_hasDeriv z (hsub t ht)) (hcont.intervalIntegrable _ _)]
  unfold tiltedTerm
  rw [← mul_assoc, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only [coefficientDeriv]
  rw [cpow_path hx, MertensFiniteZeroScore.cpow_half_line hx z.val (riemannXi_zero_re_of_RH hRH z.property),
    Complex.real_smul]
  ring

theorem tiltedSeries_integral (hRH : RiemannHypothesis) {x width : ℝ}
    (hpath : 1 ≤ path x width 1) (hw : 0 < width) (hx : 0 < x) :
    Summable (tiltedTerm width x) ∧
      ((Real.sqrt x : ℝ) : ℂ) * ∑' z, tiltedTerm width x z =
        -(∫ t in path x width 1..x, (logWeightDeriv x width t : ℂ) * ∑' z, coefficient t z) := by
  have hW : IntervalIntegrable (fun t => (logWeightDeriv x width t : ℂ)) volume (path x width 1) x :=
    (Complex.continuous_ofReal.comp_continuousOn (deriv_continuousOn hx hw)).intervalIntegrable
  have h := (integrate_zero_series hpath (path_one_le hx hw) hW).neg.congr_fun
    (fun z => tiltedTerm_eq_integral hRH hx hw z)
  refine ⟨(summable_mul_left_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne')).mp h.summable, ?_⟩
  rw [← tsum_mul_left]
  exact h.tsum_eq

noncomputable def primitiveMain (t : ℝ) : ℝ :=
  t^2/2-1/2 - Real.log (2*Real.pi)*(t-1) + constantTerm.re

noncomputable def primitiveError (t : ℝ) : ℝ :=
  psiIntegral t - (primitiveMain t - (∑' z, coefficient t z).re)

private theorem primitiveError_bound {t : ℝ} (ht : 1 ≤ t) : |primitiveError t| ≤ 1 := by
  have hp : (t : ℂ)^2/2-1/2 - (Real.log (2*Real.pi) : ℂ)*((t : ℂ)-1) =
      ((t^2/2-1/2-Real.log (2*Real.pi)*(t-1) : ℝ) : ℂ) := by
    push_cast
    rfl
  have h := (Complex.abs_re_le_norm _).trans (primitive_remainder ht)
  simpa only [hp, Complex.sub_re, Complex.add_re, Complex.ofReal_re, primitiveError,
    primitiveMain] using h

private theorem primitiveMain_hasDeriv (t : ℝ) :
    HasDerivAt primitiveMain (t-Real.log (2*Real.pi)) t := by
  convert ((((hasDerivAt_pow 2 t).div_const 2).sub_const (1/2)).sub
    (((hasDerivAt_id' t).sub_const 1).const_mul (Real.log (2*Real.pi)))).add_const constantTerm.re using 1
  · rfl
  · norm_num

private theorem primitiveMain_integral {x width : ℝ} (hx : 0 < x) (hw : 0 < width) :
    -(∫ t in path x width 1..x, logWeightDeriv x width t * primitiveMain t) =
      x*(∫ v : ℝ in (0 : ℝ)..1, weight v * Real.exp (-width*v)) - Real.log (2*Real.pi) := by
  have hcont : Continuous (fun t : ℝ => t - Real.log (2*Real.pi)) := by fun_prop
  have hsmooth : (∫ v : ℝ in (0 : ℝ)..1, weight v * (path x width v-Real.log (2*Real.pi))) =
      -(∫ t in path x width 1..x, logWeightDeriv x width t * primitiveMain t) := by
    simpa only [smul_eq_mul] using
      smooth_parts hx hw (fun t _ => primitiveMain_hasDeriv t) (hcont.intervalIntegrable _ _)
  rw [← hsmooth]
  have hC : Continuous weight := by unfold weight; fun_prop
  have h1 : Continuous (fun v : ℝ => x * (weight v * Real.exp (-width*v))) := by fun_prop
  have h2 : Continuous (fun v : ℝ => weight v * Real.log (2*Real.pi)) := by fun_prop
  rw [show (fun v : ℝ => weight v * (path x width v - Real.log (2*Real.pi))) =
      (fun v : ℝ => x*(weight v*Real.exp (-width*v)) - weight v * Real.log (2*Real.pi)) by
    funext v; unfold path; ring]
  rw [intervalIntegral.integral_sub (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, weight_mass, one_mul]

/-- The exact smoothed explicit formula with the primitive remainder retained
as one scalar integral, so its bound may be chosen independently. -/
theorem average_of_explicit_series (hRH : RiemannHypothesis) {x width : ℝ}
    (hpath : 1 ≤ path x width 1) (hw : 0 < width) (hx : 0 < x) :
    (∫ v : ℝ in (0 : ℝ)..1, weight v * Chebyshev.psi (path x width v)) =
      x*(∫ v : ℝ in (0 : ℝ)..1, weight v * Real.exp (-width*v)) - Real.log (2*Real.pi) -
        Real.sqrt x * (∑' z, tiltedTerm width x z).re -
        (∫ t in path x width 1..x, logWeightDeriv x width t * primitiveError t) := by
  let a := path x width 1
  have hab := path_one_le hx hw
  have hmain : Continuous (primitiveMain) := by unfold primitiveMain; fun_prop
  have hsC : ContinuousOn (fun t => ∑' z, coefficient t z) (Set.uIcc a x) := by
    rw [Set.uIcc_of_le hab]
    exact zero_series_continuousOn hpath
  have hsR := Complex.continuous_re.comp_continuousOn hsC
  have hpsi : ContinuousOn psiIntegral (Set.uIcc a x) := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (psiIntegral_continuousAt ((path_one_pos hx).trans_le ht.1)).continuousWithinAt
  have herr : ContinuousOn primitiveError (Set.uIcc a x) := by
    unfold primitiveError
    exact hpsi.sub (hmain.continuousOn.sub hsR)
  have hD := deriv_continuousOn hx hw
  have hD' := Complex.continuous_ofReal.comp_continuousOn hD
  have hiC := (hD'.mul hsC).intervalIntegrable (μ := volume)
  have hiA : IntervalIntegrable (fun t => logWeightDeriv x width t * primitiveMain t) volume a x :=
    (hD.mul hmain.continuousOn).intervalIntegrable
  have hiR : IntervalIntegrable (fun t => logWeightDeriv x width t * (∑' z, coefficient t z).re) volume a x :=
    (hD.mul hsR).intervalIntegrable
  have hiE : IntervalIntegrable (fun t => logWeightDeriv x width t * primitiveError t) volume a x :=
    (hD.mul herr).intervalIntegrable
  have hre : (∫ t in a..x, logWeightDeriv x width t * (∑' z, coefficient t z).re) =
      (∫ t in a..x, (logWeightDeriv x width t : ℂ) * ∑' z, coefficient t z).re := by
    simpa only [Complex.reCLM_apply, Complex.re_ofReal_mul, Function.comp_apply, Pi.mul_apply] using
      Complex.reCLM.intervalIntegral_comp_comm hiC
  have hs := congrArg Complex.re (tiltedSeries_integral hRH hpath hw hx).2
  rw [Complex.re_ofReal_mul, Complex.neg_re, ← hre] at hs
  dsimp only [a] at hiA hiR hiE hs
  rw [average_eq_primitive hx hw, show (fun t => logWeightDeriv x width t * psiIntegral t) =
      (fun t => logWeightDeriv x width t * primitiveMain t -
        logWeightDeriv x width t * (∑' z, coefficient t z).re + logWeightDeriv x width t * primitiveError t) by
    funext t; unfold primitiveError; ring]
  rw [intervalIntegral.integral_add (hiA.sub hiR) hiE, intervalIntegral.integral_sub hiA hiR]
  linarith only [primitiveMain_integral hx hw, hs]

private theorem logWeightDeriv_bound {x width t : ℝ} (hx : 0 < x) (hw : 0 < width)
    (hw' : width ≤ 1/2) (ht : t ∈ Set.Icc (path x width 1) x) :
    |logWeightDeriv x width t| ≤ (24/width+12)/(width*(x/2)^2) := by
  have hhalf : x/2 ≤ path x width 1 := by
    unfold path
    rw [mul_one]
    have h := Real.add_one_le_exp (-width)
    linarith only [mul_le_mul_of_nonneg_right (show (1/2:ℝ) ≤ Real.exp (-width) by linarith) hx.le]
  have ht' : 0 < t := (path_one_pos hx).trans_le ht.1
  let u := Real.log (x/t)/width
  have h₀ : 0 ≤ u := div_nonneg (Real.log_nonneg ((le_div_iff₀ ht').2 (by simpa using ht.2))) hw.le
  have h₁ : u ≤ 1 := by
    have hA : x/t ≤ Real.exp width := by
      apply (div_le_iff₀ ht').2
      have hh := mul_le_mul_of_nonneg_right ht.1 (Real.exp_pos width).le
      simp only [path, mul_one, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hh
      rwa [mul_comm] 
    have hB := Real.log_le_log (div_pos hx ht') hA
    rw [Real.log_exp] at hB
    exact (div_le_one hw).2 hB
  have hweight : |weight u| ≤ 12 := by
    rw [abs_of_nonneg (weight_nonneg h₀)]
    unfold weight
    calc
      _ ≤ (12 : ℝ) * 1 * 1^2 := by gcongr; linarith
      _ = _ := by norm_num
  have hp : |12*(1-u)*(1-3*u)| ≤ 24 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (12:ℝ)),
      abs_of_nonneg (sub_nonneg.mpr h₁)]
    have h : |1-3*u| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      _ ≤ (12 : ℝ)*1*2 := by gcongr; linarith
      _ = _ := by norm_num
  change |(-(12*(1-u)*(1-3*u))/width-weight u)/(width*t^2)| ≤ _
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ width*t^2)]
  have hm := abs_sub (-(12*(1-u)*(1-3*u))/width) (weight u)
  rw [abs_div, abs_neg, abs_of_pos hw] at hm
  have hN : |-(12*(1-u)*(1-3*u))/width - weight u| ≤ 24/width+12 :=
    hm.trans (add_le_add (div_le_div_of_nonneg_right hp hw.le) hweight)
  exact div_le_div₀ (by positivity) hN (by positivity) (by gcongr; exact hhalf.trans ht.1)

private theorem primitiveError_integral {x width : ℝ} (hx : 0 < x) (hw : 0 < width)
    (hw' : width ≤ 1/2) (hpath : 1 ≤ path x width 1) :
    (∫ t in path x width 1..x, logWeightDeriv x width t * primitiveError t) ≤
      4*(24/width+12)/x := by
  let a := path x width 1
  let K := (24/width+12)/(width*(x/2)^2)
  have hab := path_one_le hx hw
  have hD := deriv_continuousOn hx hw
  have hsC : ContinuousOn (fun t => ∑' z, coefficient t z) (Set.uIcc a x) := by
    rw [Set.uIcc_of_le hab]
    exact zero_series_continuousOn hpath
  have hpsi : ContinuousOn psiIntegral (Set.uIcc a x) := by
    rw [Set.uIcc_of_le hab]
    exact fun t ht => (psiIntegral_continuousAt ((path_one_pos hx).trans_le ht.1)).continuousWithinAt
  have hmain : Continuous primitiveMain := by unfold primitiveMain; fun_prop
  have herr : ContinuousOn primitiveError (Set.uIcc a x) := by
    unfold primitiveError
    exact hpsi.sub (hmain.continuousOn.sub (Complex.continuous_re.comp_continuousOn hsC))
  have horig := (hD.mul herr).intervalIntegrable (μ := volume)
  have hconst : IntervalIntegrable (fun _ => K) volume a x := intervalIntegrable_const
  have hm := intervalIntegral.integral_mono_on hab horig hconst (fun t ht => by
    calc
      _ ≤ |logWeightDeriv x width t * primitiveError t| := le_abs_self _
      _ = |logWeightDeriv x width t| * |primitiveError t| := abs_mul _ _
      _ ≤ K * 1 := mul_le_mul (logWeightDeriv_bound hx hw hw' ht)
        (primitiveError_bound (hpath.trans ht.1)) (abs_nonneg _) (by dsimp [K]; positivity)
      _ = _ := mul_one _)
  have hspan : x-a ≤ width*x := by
    dsimp [a, path]
    rw [mul_one]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-width)) hx.le
    linarith only [h]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  refine hm.trans ((mul_le_mul_of_nonneg_right hspan (show 0 ≤ K by dsimp [K]; positivity)).trans_eq ?_)
  unfold K
  field_simp [hx.ne', hw.ne']
  norm_num

theorem firstBand_path {x : ℝ} (hx : 10^12 ≤ x) : 1 ≤ path x (486e-8 : ℝ) 1 := by
  have hx0 : 0 < x := by linarith
  unfold path
  rw [mul_one]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(486e-8 : ℝ))) hx0.le
  have hhalf : x/2 ≤ x*Real.exp (-(486e-8 : ℝ)) := by linarith only [hh, hx0]
  linarith only [hhalf, hx]

/-- Use the common square-root budget at any lower endpoint. -/
theorem psi_bound_fromSignedBudget (hRH : RiemannHypothesis) {x lowRoot W : ℝ} (hx : 10^12 ≤ x)
    (hroot : 0 < lowRoot) (hroot_sq : lowRoot^2 ≤ x)
    (hS : (∑' z, tiltedTerm 486e-8 x z).re ≤ W)
    (hbudget : W + 8/lowRoot ≤ (2964e-9 - 2*(486e-8)/5)*lowRoot + 0.83865) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hw : (0:ℝ) < 486e-8 := by norm_num
  have hpath := firstBand_path hx
  have hr := primitiveError_integral hx0 hw (by norm_num) hpath
  have hr' : (∫ t in path x (486e-8 : ℝ) 1..x, logWeightDeriv x (486e-8 : ℝ) t * primitiveError t) ≤ 1 := by
    refine hr.trans ?_
    apply (div_le_one hx0).2
    norm_num at hx ⊢
    linarith
  have hlog : Real.log (2*Real.pi) ≤ 7 := by
    linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2*Real.pi by positivity), Real.pi_lt_four]
  have hs' := mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg x)
  refine budget_of_common_x Chebyshev.psi_mono hx0 hw.le hroot hroot_sq
    (by norm_num) (by norm_num) ?_ hbudget
  change _ ≤ ∫ v : ℝ in (0 : ℝ)..1, weight v * Chebyshev.psi (path x (486e-8 : ℝ) v)
  rw [average_of_explicit_series hRH hpath hw hx0]
  linarith only [hr', hlog, hs']

/-- Concrete reduction valid from the first band's lower endpoint. -/
theorem firstBand_fromSignedSum (hRH : RiemannHypothesis) {x : ℝ} (hx : 10^12 ≤ x)
    (hS : (∑' z, tiltedTerm 486e-8 x z).re ≤ 1.855) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x :=
  psi_bound_fromSignedBudget hRH hx (lowRoot := 1000000) (by norm_num)
    (by simpa only [show (1000000 : ℝ)^2 = 10^12 by norm_num] using hx)
    hS (by norm_num)

open MertensAdaptive.FixedBox in
/-- The finite signed wave and the nonoscillatory Poisson lower bound are the
two spectral inputs for the concrete width. -/
theorem firstBand_fromLow (hRH : RiemannHypothesis) {x T u P W : ℝ} (hx : 10^12 ≤ x)
    (hu : 5/2 ≤ u) (hT : 0 < T) (hscaled : 4 ≤ (486e-8 : ℝ)*T)
    (hP : P ≤ ∑' z : Low T, poisson u z.val)
    (hW : (∑' z : Low T, tiltedTerm 486e-8 x z.val).re ≤ W)
    (hbudget : W + tailFactor 486e-8 T * (((1+(u/T)^2)/u) *
      (Real.log (u/(2*Real.pi))/2 + 7/3/u - P)) ≤ 1.855) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  have hsum := (tiltedSeries_integral hRH (firstBand_path hx) (by norm_num) (by linarith : 0 < x)).1
  have hS := tiltedSum_le_of_lowSpectrum hRH (by norm_num) (by norm_num) hu hT hscaled hsum hP hW
  exact firstBand_fromSignedSum hRH hx (hS.trans hbudget)

#print axioms tiltedSeries_integral
#print axioms average_of_explicit_series
#print axioms psi_bound_fromSignedBudget
#print axioms firstBand_fromSignedSum
#print axioms firstBand_fromLow

end MertensFullGrid.TiltedKernel
