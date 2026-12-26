import Conjectures.Goldbach.ZetaTruncatedExplicitPsi
import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace ButheExactPrimitive

open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit

abbrev XiZero := {w : ℂ // riemannXi w = 0}

noncomputable def psiIntegral (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n

open Filter Topology in
theorem psiIntegral_hasDerivAt {x : ℝ} (hx : 0 ≤ x) (hNat : ∀ n : ℕ, x ≠ n) :
    HasDerivAt psiIntegral (Chebyshev.psi x) x := by
  let N := ⌊x⌋₊
  have hl : (N : ℝ) < x := lt_of_le_of_ne (Nat.floor_le hx) (hNat N).symm
  have hu : x < (N : ℝ)+1 := Nat.lt_floor_add_one x
  have heq : (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N, (y - (n : ℝ)) * vonMangoldt n) =ᶠ[𝓝 x]
      psiIntegral := by
    filter_upwards [lt_mem_nhds hl, gt_mem_nhds hu] with y hyl hyu
    have hy0 : 0 ≤ y := (Nat.cast_nonneg N).trans hyl.le
    have hf : ⌊y⌋₊ = N := (Nat.floor_eq_iff hy0).2
      ⟨hyl.le, hyu⟩
    simp only [psiIntegral, hf]
  have hs : (∑ n ∈ Finset.Icc 1 N, vonMangoldt n) =
      ∑ n ∈ Finset.Icc 0 N, vonMangoldt n := by
    apply Finset.sum_subset
    · exact Finset.Icc_subset_Icc_left (by omega)
    · intro n _ hn
      have hzero : n = 0 := by
        rw [Finset.mem_Icc] at hn
        have hnle : n ≤ N := (Finset.mem_Icc.mp ‹n ∈ Finset.Icc 0 N›).2
        omega
      simp [hzero]
  rw [Chebyshev.psi_eq_sum_Icc, ← hs]
  refine (HasDerivAt.fun_sum (u := Finset.Icc 1 N) (A' := fun n => vonMangoldt n)
    (fun n _ => ?_)).congr_of_eventuallyEq heq.symm
  simpa using ((hasDerivAt_id' x).sub_const (n : ℝ)).mul_const (vonMangoldt n)

private theorem count_eq_psi (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n) = Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc]
  apply Finset.sum_subset
  · exact Finset.Icc_subset_Icc_left (by omega)
  · intro n hn hn'
    rw [Finset.mem_Icc] at hn'
    have hnle := (Finset.mem_Icc.mp hn).2
    have hzero : n = 0 := by omega
    simp [hzero]

private theorem primitive_eq_max {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : ⌊x⌋₊ ≤ N) :
    psiIntegral x = ∑ n ∈ Finset.Icc 1 N, max (x - (n : ℝ)) 0 * vonMangoldt n := by
  unfold psiIntegral
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, max (x - (n : ℝ)) 0 * vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [max_eq_left]
      apply sub_nonneg.2
      exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx)
    _ = _ := by
      apply Finset.sum_subset (Finset.Icc_subset_Icc_right hN)
      intro n hn hlo
      have hfloor : ⌊x⌋₊ < n := by
        rw [Finset.mem_Icc] at hlo
        have hn₁ := (Finset.mem_Icc.mp hn).1
        omega
      have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hfloor)
      rw [max_eq_right (by linarith only [hnx]), zero_mul]

open Filter Topology in
theorem psiIntegral_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt psiIntegral x := by
  let N := ⌊x⌋₊ + 1
  have hN : x < (N : ℝ) := Nat.lt_succ_floor x
  have hnear : psiIntegral =ᶠ[𝓝 x]
      (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N, max (y - (n : ℝ)) 0 * vonMangoldt n) := by
    filter_upwards [lt_mem_nhds hx, gt_mem_nhds hN] with y hy hyv
    apply primitive_eq_max hy.le
    exact Nat.le_of_lt ((Nat.floor_lt hy.le).2 hyv)
  apply ContinuousAt.congr_of_eventuallyEq _ hnear
  apply Continuous.continuousAt
  apply continuous_finsetSum
  intro j hj
  fun_prop

open Filter Topology in
theorem psiIntegral_hasRightDeriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt psiIntegral (Chebyshev.psi x) (Set.Ioi x) x := by
  let N := ⌊x⌋₊
  let f (y : ℝ) := ∑ n ∈ Finset.Icc 1 N, (y - (n : ℝ)) * vonMangoldt n
  have hder : HasDerivAt f (Chebyshev.psi x) x := by
    rw [← count_eq_psi x]
    unfold f
    refine HasDerivAt.fun_sum (fun n _ => ?_)
    simpa using ((hasDerivAt_id' x).sub_const (n : ℝ)).mul_const (vonMangoldt n)
  have hnear : psiIntegral =ᶠ[𝓝[Set.Ioi x] x] f := by
    have hb := (gt_mem_nhds (Nat.lt_floor_add_one x)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[Set.Ioi x] x ≤ 𝓝 x)
    filter_upwards [hb, self_mem_nhdsWithin] with y hyl hy
    have hy' : x < y := hy
    have hfloor : ⌊y⌋₊ = N := (Nat.floor_eq_iff (hx.trans hy'.le)).2
      ⟨(Nat.floor_le hx).trans hy'.le, hyl⟩
    simp [psiIntegral, f, hfloor]
  exact hder.hasDerivWithinAt.congr_of_eventuallyEq hnear rfl

open MeasureTheory in
theorem integrate_psi_by_parts {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {W W' : ℝ → ℝ} (hW : ContinuousOn W (Set.Icc a b))
    (hW' : ∀ t ∈ Set.Ioo a b, HasDerivAt W (W' t) t)
    (hWi : IntervalIntegrable W' volume a b) :
    (∫ t in a..b, W t * Chebyshev.psi t) =
      W b * psiIntegral b - W a * psiIntegral a - (∫ t in a..b, W' t * psiIntegral t) := by
  apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
  · rwa [Set.uIcc_of_le hab]
  · rw [Set.uIcc_of_le hab]
    exact fun t ht => (psiIntegral_continuousAt (ha.trans_le ht.1)).continuousWithinAt
  · rw [min_eq_left hab, max_eq_right hab]
    exact fun t ht => (hW' t ht).hasDerivWithinAt
  · rw [min_eq_left hab, max_eq_right hab]
    exact fun t ht => psiIntegral_hasRightDeriv (ha.le.trans ht.1.le)
  · exact hWi
  · exact Chebyshev.psi_mono.intervalIntegrable

noncomputable def coefficient (x : ℝ) (w : XiZero) : ℂ :=
  (analyticOrderNatAt riemannXi w.val : ℂ) * (x : ℂ)^(w.val+1)/(w.val*(w.val+1))

noncomputable def constantTerm : ℂ :=
  ∑' w : XiZero, (analyticOrderNatAt riemannXi w.val : ℂ)/(w.val*(w.val+1))

private theorem scaled (x : ℝ) (hx : 0 < x) (w : ℂ) :
    (x : ℂ) * RealPsiAlgebra.e x w = ((x : ℂ)^(w+1)-1)/(w*(w+1)) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  rw [RealPsiAlgebra.e, Complex.cpow_add _ _ hx0, Complex.cpow_one, ← mul_div_assoc, mul_sub,
    mul_inv_cancel₀ hx0, mul_comm (x : ℂ) ((x : ℂ)^w)]

/-- Exact primitive with the affine term retained for logarithmic smoothing.
The algebra is adapted from Goldbach's RealPsiAlgebra.assemble. -/
theorem exact_primitive {x : ℝ} (hx : 1 ≤ x) :
    Summable (coefficient x) ∧
    (psiIntegral x : ℂ) =
      (x : ℂ)^2/2-1/2 - (Real.log (2*Real.pi) : ℂ)*((x : ℂ)-1) +
      constantTerm - (∑' w, coefficient x w) - (∑' k, ZetaTrivialSeries.correction x k) := by
  let m (w : XiZero) := analyticOrderNatAt riemannXi w.val
  have hx0 : 0 < x := by linarith
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hne (k : ℕ) : trivZero k + (1 : ℝ) ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp only [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at h
    linarith [k.cast_nonneg (α := ℝ)]
  obtain ⟨hPair, _, hEq⟩ := explicit_formula_real x hx 1 (Or.inl zero_lt_one) hne
  have hpair : Summable (fun w : XiZero => (m w : ℂ) * RealPsiAlgebra.e x w.val) := by
    simpa only [m, pairE, RealPsiAlgebra.e, Complex.ofReal_one, one_mul,
      Complex.cpow_neg_one] using hPair
  have hconst : Summable (fun w : XiZero => (m w : ℂ)/(w.val*(w.val+1))) := by
    apply (ZeroReciprocalConstant.norm_sum_bound (fun w : XiZero => w.val) m
      (fun w => riemannXi_zero_re_mem w.property) two_mul_xiConst_lt ?_).1
    have h := hasSum_hadamard_riemannXi (s := 1) (by rw [riemannXi_one]; norm_num)
    rw [deriv_div_riemannXi_one] at h
    simpa only [m, two_mul, Complex.ofReal_add] using h
  have hS : HasSum (coefficient x)
      ((x : ℂ)*(∑' w : XiZero, (m w : ℂ)*RealPsiAlgebra.e x w.val) + constantTerm) := by
    apply ((hpair.hasSum.mul_left (x : ℂ)).add hconst.hasSum).congr_fun
    intro w
    change coefficient x w = (x : ℂ)*((m w : ℂ)*RealPsiAlgebra.e x w.val) +
      (m w : ℂ)/(w.val*(w.val+1))
    rw [mul_left_comm, scaled x hx0]
    unfold coefficient m
    ring
  have hP : (psiIntegral x : ℂ) = (x : ℂ) *
      (RealPsiAlgebra.e x 1 - (Real.log (2*Real.pi) : ℂ)*(1-(x : ℂ)⁻¹) -
        (∑' w : XiZero, (m w : ℂ)*RealPsiAlgebra.e x w.val) -
        ∑' k, RealPsiAlgebra.e x (ZetaTrivialSeries.point k)) := by
    have heq : (psiIntegral x : ℂ) =
      (x : ℂ) * ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℝ)*(1-(n : ℝ)/x) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_inj, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n hn
      field_simp
    rw [heq]
    congr 1
    simpa only [m, pairE, RealPsiAlgebra.e, Complex.ofReal_one, one_mul, Complex.cpow_neg_one,
      Real.rpow_one, Real.rpow_neg_one, Complex.ofReal_sub, Complex.ofReal_inv,
      trivZero, ZetaTrivialSeries.point] using hEq
  have hT : (x : ℂ)*(∑' k, RealPsiAlgebra.e x (ZetaTrivialSeries.point k)) =
      ∑' k, ZetaTrivialSeries.correction x k := by
    rw [← tsum_mul_left]
    exact tsum_congr (fun k => scaled x hx0 _)
  have h1 : (x : ℂ)*RealPsiAlgebra.e x 1 = (x : ℂ)^2/2-1/2 := by
    rw [scaled x hx0, show (1+1 : ℂ)=2 by norm_num, Complex.cpow_ofNat]
    ring
  have hlog : (x : ℂ)*((Real.log (2*Real.pi) : ℂ)*(1-(x : ℂ)⁻¹)) =
      (Real.log (2*Real.pi) : ℂ)*((x : ℂ)-1) := by
    rw [mul_left_comm, mul_sub, mul_one, mul_inv_cancel₀ hxC]
  refine ⟨hS.summable, ?_⟩
  rw [hP, mul_sub,mul_sub,mul_sub,h1,hlog,hT,hS.tsum_eq]
  abel

theorem primitive_remainder {x : ℝ} (hx : 1 ≤ x) :
    ‖(psiIntegral x : ℂ) -
      ((x : ℂ)^2/2-1/2 - (Real.log (2*Real.pi) : ℂ)*((x : ℂ)-1) +
        constantTerm - (∑' w, coefficient x w))‖ ≤ 1 := by
  rw [(exact_primitive hx).2, sub_right_comm, sub_self, zero_sub, norm_neg]
  exact (ZetaTrivialSeries.bound x hx).2

noncomputable def zeroMass (w : XiZero) : ℝ :=
  (analyticOrderNatAt riemannXi w.val : ℝ) / ‖w.val‖^2

theorem zeroMass_summable : Summable zeroMass := by
  unfold zeroMass
  simpa only [Real.rpow_two] using
    (summable_riemannXi_zeros_rpow (τ := 2) (by norm_num))

theorem coefficient_continuous (w : XiZero) : Continuous (fun t => coefficient t w) := by
  have hr : 0 < (w.val + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith only [(riemannXi_zero_re_mem w.property).1]
  unfold coefficient
  exact (Continuous.const_mul (Complex.continuous_ofReal_cpow_const hr) _).div_const _

theorem coefficient_bound {t b : ℝ} (h₁ : 1 ≤ t) (h₂ : t ≤ b) (w : XiZero) :
    ‖coefficient t w‖ ≤ b^2 * zeroMass w := by
  have hr := riemannXi_zero_re_mem w.property
  have hw₀ : 0 < ‖w.val‖ := norm_pos_iff.mpr (riemannXi_zero_ne_zero w.property)
  have hdist : ‖w.val‖ ≤ ‖w.val+1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, add_zero]
    nlinarith only [hr.1]
  have hp : t^(w.val.re+1) ≤ b^2 := by
    calc
      _ ≤ t^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h₁ (by linarith only [hr.2])
      _ ≤ _ := by rw [Real.rpow_two]; gcongr
  have hd : ‖w.val‖^2 ≤ ‖w.val‖*‖w.val+1‖ := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hdist hw₀.le
  have hk : ‖(t : ℂ)^(w.val+1)‖ ≤ b^2 := by
    rwa [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith only [h₁]),
      Complex.add_re, Complex.one_re]
  unfold coefficient
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ ((analyticOrderNatAt riemannXi w.val : ℝ)*b^2) / ‖w.val‖^2 :=
      div_le_div₀ (by positivity) (by gcongr) (by positivity) hd
    _ = b^2 * zeroMass w := by dsimp [zeroMass]; ring

theorem zero_series_continuousOn {a b : ℝ} (ha : 1 ≤ a) :
    ContinuousOn (fun t => ∑' w, coefficient t w) (Set.Icc a b) := by
  apply continuousOn_tsum (fun w => (coefficient_continuous w).continuousOn)
    (zeroMass_summable.mul_left (b^2))
  exact fun w t ht => coefficient_bound (ha.trans ht.1) ht.2 w

open MeasureTheory in
/-- The primitive zero series can be exchanged with any integrable weight on a compact
positive interval. The dominating sequence uses the unconditional Xi zero count. -/
theorem integrate_zero_series {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) {W : ℝ → ℂ}
    (hW : IntervalIntegrable W volume a b) :
    HasSum (fun w : XiZero => ∫ t in a..b, W t * coefficient t w)
      (∫ t in a..b, W t * ∑' w, coefficient t w) := by
  let : Countable XiZero := countable_riemannXi_zeros
  have hs := zeroMass_summable
  let q (w : XiZero) (t : ℝ) : ℝ := ‖W t‖ * (b^2 * zeroMass w)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence q
  · intro w
    exact hW.aestronglyMeasurable_restrict_uIoc.mul (coefficient_continuous w).aestronglyMeasurable
  · intro w
    filter_upwards [] with t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (coefficient_bound (ha.trans ht.1.le) ht.2 w) (norm_nonneg _)
  · exact Filter.Eventually.of_forall fun t _ => (hs.mul_left _).mul_left _
  · have heq (t : ℝ) : (∑' w, q w t) = ‖W t‖*(b^2*(∑' w, zeroMass w)) := by
      simp [q, tsum_mul_left]
    simp_rw [heq]
    exact hW.norm.mul_const _
  · filter_upwards [] with t ht
    rw [Set.uIoc_of_le hab] at ht
    exact ((exact_primitive (ha.trans ht.1.le)).1.hasSum).mul_left (W t)

end ButheExactPrimitive

#print axioms ButheExactPrimitive.exact_primitive
#print axioms ButheExactPrimitive.primitive_remainder

#print axioms ButheExactPrimitive.psiIntegral_hasDerivAt

#print axioms ButheExactPrimitive.integrate_zero_series

#print axioms ButheExactPrimitive.integrate_psi_by_parts
