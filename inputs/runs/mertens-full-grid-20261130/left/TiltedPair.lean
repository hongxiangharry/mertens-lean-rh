import TiltedSpectrum

namespace MertensFullGrid.TiltedKernel

open Complex MeasureTheory Set Filter Topology SchoenfeldRH ButheExactPrimitive

noncomputable def linePoint (g : ℝ) : ℂ := (1/2 : ℂ) + (g : ℂ)*I

private noncomputable def angle (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*I)

private theorem angle_norm (t : ℝ) : ‖angle t‖ = 1 := by simp [angle, Complex.norm_exp]

private theorem angle_drift (a b : ℝ) : ‖angle a-angle b‖ ≤ 2*|a-b| := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [angle, Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, two_mul]
  exact add_le_add (Real.abs_cos_sub_cos_le a b) (Real.abs_sin_sub_sin_le a b)

private noncomputable def dampedIntegrand (width u g v : ℝ) : ℂ :=
  ((weight v * Real.exp (-width*v/2) : ℝ) : ℂ) * angle (g*(u-width*v))

noncomputable def dampedWave (width u g : ℝ) : ℂ :=
  ∫ v : ℝ in (0 : ℝ)..1, dampedIntegrand width u g v

private theorem dampedIntegrand_continuous (width u g : ℝ) :
    Continuous (dampedIntegrand width u g) := by unfold dampedIntegrand weight angle; fun_prop

private theorem dampedWeight_bound {width v : ℝ} (hw : 0 ≤ width) (hv : 0 ≤ v) :
    weight v * Real.exp (-width*v/2) ≤ weight v := by
  have h : Real.exp (-width*v/2) ≤ 1 := by
    rw [← Real.exp_zero, Real.exp_le_exp]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hv) (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (weight_nonneg hv)

theorem dampedWave_norm {width : ℝ} (hw : 0 ≤ width) (u g : ℝ) :
    ‖dampedWave width u g‖ ≤ 1 := by
  unfold dampedWave
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (a := (0:ℝ)) (b := 1) (g := weight) (by norm_num) ?_ ?_).trans_eq weight_mass
  · filter_upwards with v hv
    have hv0 : 0 ≤ v := hv.1.le
    rw [dampedIntegrand, norm_mul, angle_norm, mul_one, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (weight_nonneg hv0) (Real.exp_pos _).le)]
    exact dampedWeight_bound hw hv0
  · exact (by unfold weight; fun_prop : Continuous weight).intervalIntegrable _ _

theorem dampedWave_drift {width : ℝ} (hw : 0 ≤ width) (u g h : ℝ) :
    ‖dampedWave width u g-dampedWave width u h‖ ≤ 2*|g-h| *(|u|+(2/5)*width) := by
  unfold dampedWave
  rw [← intervalIntegral.integral_sub
      ((dampedIntegrand_continuous width u g).intervalIntegrable _ _)
      ((dampedIntegrand_continuous width u h).intervalIntegrable _ _)]
  let major (v : ℝ) := 2*|g-h| *(|u| *weight v + width*(v*weight v))
  have hci : Continuous major := by unfold major weight; fun_prop
  have hbound : ‖∫ v in (0 : ℝ)..1, (dampedIntegrand width u g v-dampedIntegrand width u h v)‖ ≤
      ∫ v in (0 : ℝ)..1, major v := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ (hci.intervalIntegrable _ _)
    filter_upwards with v hv
    have hv0 : 0 ≤ v := hv.1.le
    have he := angle_drift (g*(u-width*v)) (h*(u-width*v))
    rw [show g*(u-width*v)-h*(u-width*v) = (g-h)*(u-width*v) by ring, abs_mul] at he
    have hr : |u-width*v| ≤ |u|+width*v := by
      simpa only [abs_of_nonneg (mul_nonneg hw hv0)] using abs_sub u (width*v)
    have h0 : 0 ≤ weight v*Real.exp (-width*v/2) := mul_nonneg (weight_nonneg hv0) (Real.exp_pos _).le
    unfold dampedIntegrand
    rw [← mul_sub, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
    calc
      _ ≤ weight v*(2*|g-h| *(|u|+width*v)) := by
        have he' : ‖angle (g*(u-width*v))-angle (h*(u-width*v))‖ ≤
            2*|g-h| * (|u|+width*v) := he.trans (by rw [mul_assoc]; gcongr)
        exact mul_le_mul (dampedWeight_bound hw hv0) he' (norm_nonneg _) (weight_nonneg hv0)
      _ = major v := by unfold major; ring
  refine hbound.trans_eq ?_
  unfold major
  have hweight : Continuous weight := by unfold weight; fun_prop
  have hvweight : Continuous (fun v : ℝ => v*weight v) := by fun_prop
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hweight.const_mul |u|).intervalIntegrable _ _)
      ((hvweight.const_mul width).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    weight_mass, weight_first_moment]
  ring

noncomputable def pairedValue (width u g : ℝ) : ℂ := (2 : ℂ) * ((linePoint g)⁻¹*dampedWave width u g)

private theorem linePoint_norm_lower (g : ℝ) : |g| ≤ ‖linePoint g‖ := by
  simpa [linePoint, Complex.mul_im] using Complex.abs_im_le_norm (linePoint g)

private theorem linePoint_ne_zero (g : ℝ) : linePoint g ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  simp [linePoint, Complex.mul_re] at hh

theorem pairedValue_norm {width g : ℝ} (hw : 0 ≤ width) (hg : 0 < g) (u : ℝ) :
    ‖pairedValue width u g‖ ≤ 2/g := by
  have hnorm : ‖(linePoint g)⁻¹‖ ≤ 1/g := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hg (by simpa only [abs_of_pos hg] using linePoint_norm_lower g)
  unfold pairedValue
  rw [norm_mul, norm_mul, show (2 : ℝ)/g = (2 : ℝ)*((1/g)*1) by ring]
  norm_num only [Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hnorm (dampedWave_norm hw u g)
    (norm_nonneg _) (by positivity)) (by norm_num)

theorem pairedValue_drift {width g h m : ℝ} (hw : 0 ≤ width) (hm : 0 < m)
    (hg : m ≤ |g|) (hh : m ≤ |h|) (u : ℝ) :
    ‖pairedValue width u g-pairedValue width u h‖ ≤
       2*|g-h| *(2*(|u|+(2/5)*width)/m + 1/m^2) := by
  have hmg := hg.trans (linePoint_norm_lower g)
  have hmh := hh.trans (linePoint_norm_lower h)
  have hInv : ‖(linePoint g)⁻¹-(linePoint h)⁻¹‖ ≤ |g-h|/m^2 := by
    rw [inv_sub_inv (linePoint_ne_zero g) (linePoint_ne_zero h), norm_div, norm_mul]
    have he : ‖linePoint h-linePoint g‖ = |g-h| := by
      rw [show linePoint h-linePoint g = ((h-g:ℝ):ℂ)*I by
        unfold linePoint; push_cast; ring]
      rw [norm_mul, Complex.norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_sub_comm]
    rw [he, pow_two]
    gcongr
  have hnormInv : ‖(linePoint g)⁻¹‖ ≤ 1/m := by
    rw [norm_inv, ← one_div]
    exact one_div_le_one_div_of_le hm hmg
  have hr : pairedValue width u g-pairedValue width u h = (2 : ℂ) *
      ((linePoint g)⁻¹*(dampedWave width u g-dampedWave width u h) +
      ((linePoint g)⁻¹-(linePoint h)⁻¹)*dampedWave width u h) := by
    unfold pairedValue
    ring
  rw [hr, norm_mul]
  norm_num only [Complex.norm_ofNat]
  have hs := norm_add_le
    ((linePoint g)⁻¹ * (dampedWave width u g-dampedWave width u h))
    (((linePoint g)⁻¹-(linePoint h)⁻¹) * dampedWave width u h)
  rw [mul_assoc (2 : ℝ) |g-h|]
  refine mul_le_mul_of_nonneg_left (hs.trans ?_) (show (0 : ℝ) ≤ 2 by norm_num)
  rw [norm_mul, norm_mul]
  calc
    _ ≤ (1/m)*(2*|g-h| *(|u|+(2/5)*width))+(|g-h|/m^2)*1 := by
      exact add_le_add
        (mul_le_mul hnormInv (dampedWave_drift hw u g h) (norm_nonneg _) (by positivity))
        (mul_le_mul hInv (dampedWave_norm hw u h) (norm_nonneg _) (by positivity))
    _ = |g-h| *(2*(|u|+(2/5)*width)/m + 1/m^2) := by ring

theorem dampedWave_as_Laplace (width u g : ℝ) :
    dampedWave width u g = angle (g*u) *
      ∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ)*Complex.exp (-(width : ℂ)*linePoint g*v) := by
  unfold dampedWave
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v _
  unfold dampedIntegrand angle linePoint
  rw [Complex.ofReal_mul, Complex.ofReal_exp]
  let A : ℂ := (↑(-width*v/2):ℂ)
  let B : ℂ := (↑(g*(u-width*v)):ℂ)*I
  let C : ℂ := (↑(g*u):ℂ)*I
  let D : ℂ := -(width:ℂ)*(1/2+(g:ℂ)*I)*v
  change (weight v : ℂ) * Complex.exp A * Complex.exp B =
    Complex.exp C * ((weight v : ℂ) * Complex.exp D)
  have he : A+B = C+D := by
    dsimp [A,B,C,D]
    push_cast
    ring
  calc
    _ = (weight v : ℂ) * Complex.exp (A+B) := by rw [Complex.exp_add]; ring
    _ = (weight v : ℂ) * Complex.exp (C+D) := by rw [he]
    _ = _ := by rw [Complex.exp_add]; ring

/-- The coefficient at log argument zero contains all damping. The log
argument only introduces a unit complex phase. -/
theorem pairedValue_phase (width u g : ℝ) :
    pairedValue width u g = pairedValue width 0 g * Complex.exp (((g*u : ℝ) : ℂ)*I) := by
  unfold pairedValue
  rw [dampedWave_as_Laplace width u g, dampedWave_as_Laplace width 0 g]
  simp only [angle, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  ring

/-- The exact complex value evaluated at each streamed positive ordinate, before taking its real part. -/
theorem pairedValue_closed (width u g : ℝ) (hw : width ≠ 0) :
    pairedValue width u g = (2 : ℂ) * ((linePoint g)⁻¹*angle (g*u) *
      (12*(((width : ℂ)*linePoint g)^2-4*((width : ℂ)*linePoint g)+6-
        (2*((width : ℂ)*linePoint g)+6)*Complex.exp (-((width : ℂ)*linePoint g))) /
        ((width : ℂ)*linePoint g)^4)) := by
  unfold pairedValue
  rw [dampedWave_as_Laplace]
  have hn : (width : ℂ)*linePoint g ≠ 0 := mul_ne_zero (by simpa using hw) (linePoint_ne_zero g)
  have h := transform ((width : ℂ)*linePoint g) hn
  simp only [neg_mul] at h ⊢
  rw [h]
  ring

#print axioms dampedWave_norm
#print axioms dampedWave_drift
#print axioms pairedValue_norm
#print axioms pairedValue_drift
#print axioms pairedValue_closed
#print axioms pairedValue_phase

theorem pairedValue_zero_closed (width g : ℝ) (hw : width ≠ 0) :
    let z := linePoint g
    let a := (width : ℂ)*z
    pairedValue width 0 g = 24*(a*a-4*a+6-(2*a+6)*Complex.exp (-a))/(a^4*z) := by
  dsimp only
  rw [pairedValue_closed width 0 g hw]
  simp only [angle, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    mul_one, div_eq_mul_inv, mul_inv_rev]
  ring

#print axioms pairedValue_zero_closed

end MertensFullGrid.TiltedKernel
