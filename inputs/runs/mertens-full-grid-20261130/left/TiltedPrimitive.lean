import TiltedKernel
import ButheExactPrimitive

/-! A backwards logarithmic integral can be reduced to the exact primitive
without requiring differentiability of `psi` at prime powers. -/

namespace MertensFullGrid.TiltedKernel

open MeasureTheory ButheExactPrimitive

noncomputable def path (x width v : ℝ) : ℝ := x * Real.exp (-width*v)

noncomputable def logWeight (x width t : ℝ) : ℝ :=
  weight (Real.log (x/t)/width)/(width*t)

noncomputable def logWeightDeriv (x width t : ℝ) : ℝ :=
  let u := Real.log (x/t)/width
  (-(12*(1-u)*(1-3*u))/width - weight u)/(width*t^2)

theorem path_one_pos {x width : ℝ} (hx : 0 < x) : 0 < path x width 1 :=
  mul_pos hx (Real.exp_pos _)

theorem path_one_le {x width : ℝ} (hx : 0 < x) (hw : 0 < width) : path x width 1 ≤ x := by
  unfold path
  simpa only [mul_one, Real.exp_zero] using mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_nonpos.mpr hw.le)) hx.le

private theorem logWeight_path {x width : ℝ} (hx : 0 < x) (hw : 0 < width) (v : ℝ) :
    logWeight x width (path x width v) = weight v / (width * path x width v) := by
  have h : x/path x width v = Real.exp (width*v) := by
    unfold path
    rw [neg_mul, Real.exp_neg, div_mul_eq_div_div, div_self hx.ne', div_inv_eq_mul, one_mul]
  rw [logWeight, h, Real.log_exp, mul_comm width v, mul_div_cancel_right₀ _ hw.ne']

private theorem path_hasDeriv (x width v : ℝ) :
    HasDerivAt (path x width) (-width * path x width v) v := by
  convert (((hasDerivAt_id' v).const_mul (-width)).exp.const_mul x) using 1
  · unfold path
    simp only [neg_mul]
  · unfold path
    simp only [mul_one, neg_mul]
    ring

private theorem weight_hasDeriv (v : ℝ) :
    HasDerivAt weight (12*(1-v)*(1-3*v)) v := by
  convert (((((hasDerivAt_id' v).const_mul 12)).mul
    (((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id' v)).pow 2))) using 1
  · rfl
  · simp [Pi.sub_apply]
    ring

private theorem logWeight_hasDeriv {x width t : ℝ} (hx : 0 < x) (hw : 0 < width) (ht : 0 < t) :
    HasDerivAt (logWeight x width) (logWeightDeriv x width t) t := by
  have hlog : HasDerivAt (fun s : ℝ => Real.log (x/s) / width) (-1/t/width) t := by
    convert (((hasDerivAt_const t x).div (hasDerivAt_id' t) ht.ne').log
      (div_pos hx ht).ne').div_const width using 1
    simp only [Pi.div_apply]
    field_simp [hx.ne', ht.ne', hw.ne']
    simp
  convert (((weight_hasDeriv (Real.log (x/t)/width)).comp t hlog).div
    ((hasDerivAt_id' t).const_mul width) (mul_pos hw ht).ne') using 1
  · rfl
  · dsimp [logWeightDeriv, Function.comp_def]
    field_simp [ht.ne', hw.ne']

theorem deriv_continuousOn {x width : ℝ} (hx : 0 < x) (hw : 0 < width) :
    ContinuousOn (logWeightDeriv x width) (Set.uIcc (path x width 1) x) := by
  rw [Set.uIcc_of_le (path_one_le hx hw)]
  intro t ht
  have ht0 := (path_one_pos (width := width) hx).trans_le ht.1
  unfold logWeightDeriv weight
  fun_prop (disch := positivity)

private theorem logWeight_at_left {x width : ℝ} (hx : 0 < x) (hw : 0 < width) :
    logWeight x width (path x width 1) = 0 := by
  rw [logWeight_path hx hw]
  simp [weight]

private theorem logWeight_at_right {x width : ℝ} (hx : 0 < x) (hw : 0 < width) :
    logWeight x width x = 0 := by
  simpa [path, weight] using logWeight_path hx hw 0

/-- The logarithmic change of variables applies to arbitrary real or complex
integrands, including the discontinuous original Chebyshev function. -/
theorem weighted_change {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (g : ℝ → E) {x width : ℝ} (hx : 0 < x) (hw : 0 < width) :
    (∫ v : ℝ in (0 : ℝ)..1, weight v • g (path x width v)) =
      ∫ t in path x width 1..x, logWeight x width t • g t := by
  have hp : Continuous (path x width) := by unfold path; fun_prop
  let G := fun t => logWeight x width t • g t
  have hchange := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
    (f := path x width) (f' := fun v => -width*path x width v) (g := G) (a := 0) (b := 1)
    hp.continuousOn (fun v _ => path_hasDeriv x width v)
    (fun v _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw.le)
      (show 0 ≤ path x width v from mul_nonneg hx.le (Real.exp_pos _).le))
  have hintegrand (v : ℝ) : (-width*path x width v) • (G ∘ path x width) v =
      -(weight v • g (path x width v)) := by
    simp only [Function.comp_apply, G, logWeight_path hx hw, smul_smul, ← neg_smul]
    have hp0 : 0 < path x width v := mul_pos hx (Real.exp_pos _)
    congr 1
    field_simp [hw.ne', hp0.ne']
  have hpath0 : path x width 0 = x := by simp [path]
  simp only [hintegrand, hpath0, intervalIntegral.integral_neg] at hchange
  rw [intervalIntegral.integral_symm (a := path x width 1) (b := x)] at hchange
  exact neg_injective hchange

theorem average_eq_primitive {x width : ℝ} (hx : 0 < x) (hw : 0 < width) :
    (∫ v : ℝ in (0 : ℝ)..1, weight v * Chebyshev.psi (path x width v)) =
      -(∫ t in path x width 1..x, logWeightDeriv x width t * psiIntegral t) := by
  have ha := path_one_pos (width := width) hx
  have hb := path_one_le hx hw
  have hW : ContinuousOn (logWeight x width) (Set.Icc (path x width 1) x) := by
    intro t ht
    exact (logWeight_hasDeriv hx hw (ha.trans_le ht.1)).continuousAt.continuousWithinAt
  have hWi := (deriv_continuousOn hx hw).intervalIntegrable (μ := volume)
  have hparts := integrate_psi_by_parts ha hb hW
    (fun t ht => logWeight_hasDeriv hx hw (ha.trans ht.1)) hWi
  rw [logWeight_at_left hx hw, logWeight_at_right hx hw, zero_mul, zero_mul, sub_self, zero_sub] at hparts
  exact (weighted_change Chebyshev.psi hx hw).trans hparts

theorem smooth_parts {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f f' : ℝ → E} {x width : ℝ} (hx : 0 < x) (hw : 0 < width)
    (hf : ∀ t ∈ Set.uIcc (path x width 1) x, HasDerivAt f (f' t) t)
    (hf' : IntervalIntegrable f' volume (path x width 1) x) :
    (∫ v : ℝ in (0 : ℝ)..1, weight v • f' (path x width v)) =
      -(∫ t in path x width 1..x, logWeightDeriv x width t • f t) := by
  rw [weighted_change f' hx hw]
  have hleft : ∀ t ∈ Set.uIcc (path x width 1) x,
      HasDerivAt (logWeight x width) (logWeightDeriv x width t) t := by
    rw [Set.uIcc_of_le (path_one_le hx hw)]
    exact fun t ht => logWeight_hasDeriv hx hw ((path_one_pos hx).trans_le ht.1)
  rw [intervalIntegral.integral_smul_deriv_eq_deriv_smul hleft hf
    (deriv_continuousOn hx hw).intervalIntegrable hf', logWeight_at_left hx hw,
    logWeight_at_right hx hw, zero_smul, zero_smul, sub_self, zero_sub]

#print axioms average_eq_primitive
#print axioms smooth_parts

end MertensFullGrid.TiltedKernel
