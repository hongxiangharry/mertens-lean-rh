import FixedBox
import Conjectures.Goldbach.RHFourWheelMertensLower

/-! Fixed-width-in-log moving averages with an explicit, subtractable spectral tail. -/

namespace MertensAdaptive.FixedBox

open Complex SchoenfeldRH ButheExactPrimitive MertensFiniteZeroScore

abbrev Low (T : ℝ) := {z : XiZero // |z.val.im| ≤ T}
abbrev High (T : ℝ) := {z : XiZero // T < |z.val.im|}

noncomputable def boxFactor (r : ℝ) (z : XiZero) : ℂ :=
  (analyticOrderNatAt riemannXi z.val : ℂ) *
    (1 - (r : ℂ)^(z.val+1)) / (((1-r : ℝ) : ℂ) * (z.val*(z.val+1)))

noncomputable def boxTerm (r x : ℝ) (z : XiZero) : ℂ :=
  boxFactor r z * phase x z.val.im

noncomputable def poisson (u : ℝ) (z : XiZero) : ℝ :=
  (analyticOrderNatAt riemannXi z.val : ℝ) * (u / (u^2+z.val.im^2))

private theorem box_split (hRH : RiemannHypothesis) {r x : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 0 < x) (z : XiZero) :
    zeroDifference (r*x) x z = (((1-r)*x*Real.sqrt x : ℝ) : ℂ) * boxTerm r x z := by
  have h1 : (1-r : ℂ) ≠ 0 := by
    intro he
    have hr' := congrArg Complex.re he
    simp at hr'
    linarith
  have hpow : (x : ℂ)^(z.val+1) = (x : ℂ) * (Real.sqrt x : ℂ) * phase x z.val.im := by
    rw [Complex.cpow_add _ _ (by exact_mod_cast hx.ne'), Complex.cpow_one,
      cpow_half_line hx z.val (riemannXi_zero_re_of_RH hRH z.property)]
    ring
  unfold zeroDifference ButheExactPrimitive.coefficient boxTerm boxFactor
  rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr.le hx.le, hpow]
  push_cast
  field_simp

private theorem boxTerm_summable (hRH : RiemannHypothesis) {r x : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 1 ≤ r*x) (hx' : 1 ≤ x) :
    Summable (boxTerm r x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx'
  have h := (exact_primitive hx').1.sub (exact_primitive hx).1
  change Summable (zeroDifference (r*x) x) at h
  have e := h.congr (box_split hRH hr hr1 hx0)
  exact (summable_mul_left_iff (Complex.ofReal_ne_zero.mpr
    (mul_pos (mul_pos (sub_pos.mpr hr1) hx0) (Real.sqrt_pos.mpr hx0)).ne')).mp e

/-- The finite coefficient depends on the fixed ratio and the zero, while the
pairing and evaluation arguments see only the phase at each value of `log x`. -/
theorem deficit_of_box (hRH : RiemannHypothesis) {r x S : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 1 ≤ r*x) (hx' : 1 ≤ x)
    (hS : (∑' z : XiZero, boxTerm r x z).re ≤ S) :
    x - Chebyshev.psi x ≤ (1-r)*x/2 + Real.log (2*Real.pi) +
      Real.sqrt x * S + 2/((1-r)*x) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx'
  have hlt : r*x < x := by simpa using mul_lt_mul_of_pos_right hr1 hx0
  have hpos : 0 < (1-r)*x := mul_pos (sub_pos.mpr hr1) hx0
  have he : (∑' z : XiZero, zeroDifference (r*x) x z) =
      (((1-r)*x*Real.sqrt x : ℝ) : ℂ) * (∑' z : XiZero, boxTerm r x z) := by
    rw [tsum_congr (box_split hRH hr hr1 hx0), tsum_mul_left]
  have hS' : (∑' z : XiZero, zeroDifference (r*x) x z).re ≤ (1-r)*x*Real.sqrt x*S := by
    rw [he, Complex.re_ofReal_mul]
    gcongr
  have hd := deficit_of_difference hx hlt hS'
  rw [show x-r*x = (1-r)*x by ring] at hd
  refine hd.trans_eq ?_
  field_simp [hpos.ne']
  ring

private theorem poisson_nonneg {u : ℝ} (hu : 0 ≤ u) (z : XiZero) :
    0 ≤ poisson u z := mul_nonneg (Nat.cast_nonneg _) (div_nonneg hu (by positivity))

/-- A certified subset of the low zeros already suffices for the Poisson subtraction. -/
theorem poisson_lower_of_finset (hRH : RiemannHypothesis) {u T : ℝ} (hu : 0 < u)
    (S : Finset (Low T)) :
    (∑ z ∈ S, poisson u z.val) ≤ ∑' z : Low T, poisson u z.val := by
  exact ((hasSum_poisson hRH hu).summable.subtype
    (fun z : XiZero => |z.val.im| ≤ T)).sum_le_tsum S (fun z _ => poisson_nonneg hu.le z.val)

private theorem tail_kernel {u T : ℝ} (hu : 0 < u) (hT : 0 < T) (z : High T) :
    1/(z.val.val.im)^2 ≤ ((1+(u/T)^2)/u) * (u/(u^2+z.val.val.im^2)) := by
  have hγ : T < |z.val.val.im| := z.property
  have hγ0 : 0 < (z.val.val.im)^2 := by
    rw [← sq_abs]
    exact sq_pos_of_pos (hT.trans hγ)
  have hT2 : T^2 ≤ (z.val.val.im)^2 :=
    (pow_le_pow_left₀ hT.le hγ.le 2).trans_eq (sq_abs _)
  have hd : 0 < u^2 + z.val.val.im^2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ (u/T)^2 by positivity)
  have hei : (u/T)^2 * T^2 = u^2 := by field_simp
  rw [hei] at hmul
  rw [show ((1+(u/T)^2)/u)*(u/(u^2+z.val.val.im^2)) = (1+(u/T)^2)/(u^2+z.val.val.im^2) by
    field_simp [hu.ne']]
  exact (div_le_div_iff₀ hγ0 hd).2 (by nlinarith only [hmul])

/-- Subtract the independently bounded low-frequency Poisson sum before
estimating the reciprocal-square tail. No zero count or termwise high-zero
certificates are required for the tail estimate. -/
theorem reciprocalTail (hRH : RiemannHypothesis) {u T P : ℝ}
    (hu : 5/2 ≤ u) (hT : 0 < T) (hP : P ≤ ∑' z : Low T, poisson u z.val) :
    Summable (fun z : High T => (analyticOrderNatAt riemannXi z.val.val : ℝ)/z.val.val.im^2) ∧
    (∑' z : High T, (analyticOrderNatAt riemannXi z.val.val : ℝ)/z.val.val.im^2) ≤
      ((1+(u/T)^2)/u) * (Real.log (u/(2*Real.pi))/2 + 7/3/u - P) := by
  have hu0 : 0 < u := by linarith
  let K := (1+(u/T)^2)/u
  have hK : 0 ≤ K := by positivity
  have hsum : HasSum (poisson u)
      (deriv riemannXi ((u+1/2 : ℝ) : ℂ)/riemannXi ((u+1/2 : ℝ) : ℂ)).re :=
    hasSum_poisson hRH hu0
  have hsub : Summable (fun z : High T => poisson u z.val) := hsum.summable.subtype _
  have hsplit := hsum.summable.tsum_subtype_add_tsum_subtype_compl
    {z : XiZero | |z.val.im| ≤ T}
  let E : {z : XiZero // ¬ |z.val.im| ≤ T} ≃ High T :=
    Equiv.subtypeEquivRight (fun _ => not_le)
  have hEq := E.tsum_eq (fun z : High T => poisson u z.val)
  change (∑' z : {z : XiZero // ¬ |z.val.im| ≤ T}, poisson u z.val) =
      ∑' z : High T, poisson u z.val at hEq
  change (∑' z : Low T, poisson u z.val) +
      (∑' z : {z : XiZero // ¬ |z.val.im| ≤ T}, poisson u z.val) = _ at hsplit
  rw [hEq, hsum.tsum_eq] at hsplit
  have hT' : (∑' z : High T, poisson u z.val) ≤
      Real.log (u/(2*Real.pi))/2 + 7/3/u - P := by
    linarith only [hsplit, hP, re_logDeriv_riemannXi_le hu]
  have hd := fun z : High T => mul_le_mul_of_nonneg_left (tail_kernel hu0 hT z)
    (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt riemannXi z.val.val))
  have hcmp (z : High T) : (analyticOrderNatAt riemannXi z.val.val : ℝ)/z.val.val.im^2 ≤
      K * poisson u z.val := by
    unfold poisson K
    convert hd z using 1 <;> ring
  have hs := Summable.of_nonneg_of_le (fun z : High T => by positivity) hcmp (hsub.mul_left K)
  refine ⟨hs, ?_⟩
  exact (hs.tsum_le_tsum hcmp (hsub.mul_left K)).trans (by
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hT' hK)

theorem boxTerm_tail {r x T : ℝ} (hRH : RiemannHypothesis)
    (hr : 0 < r) (hr1 : r < 1) (hT : 0 < T) (z : High T) :
    ‖boxTerm r x z.val‖ ≤ ((1+r*Real.sqrt r)/(1-r)) *
      ((analyticOrderNatAt riemannXi z.val.val : ℝ)/z.val.val.im^2) := by
  have hd : 0 < 1-r := sub_pos.mpr hr1
  have hphase (t γ : ℝ) : ‖phase t γ‖ = 1 := by simp [phase, Complex.norm_exp]
  have him0 : 0 < |z.val.val.im| := hT.trans z.property
  have hA := Complex.abs_im_le_norm z.val.val
  have hB : |z.val.val.im| ≤ ‖z.val.val+1‖ := by
    simpa using Complex.abs_im_le_norm (z.val.val+1)
  have hD : (z.val.val.im)^2 ≤ ‖z.val.val‖*‖z.val.val+1‖ := by
    rw [← sq_abs, pow_two]
    gcongr
  have hrho : ‖(r : ℂ)^(z.val.val+1)‖ = r*Real.sqrt r := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr.ne'), Complex.cpow_one,
      cpow_half_line hr z.val.val (riemannXi_zero_re_of_RH hRH z.val.property)]
    simp only [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg hr.le, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  have hN : ‖1-(r : ℂ)^(z.val.val+1)‖ ≤ 1+r*Real.sqrt r := by
    simpa only [norm_one, hrho] using norm_sub_le (1 : ℂ) ((r : ℂ)^(z.val.val+1))
  have hpos : 0 < (1-r)*z.val.val.im^2 := mul_pos hd (by
    rw [← sq_abs]
    exact sq_pos_of_pos him0)
  unfold boxTerm boxFactor
  simp only [norm_mul, hphase, mul_one, norm_div, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hd]
  have e : ((1+r*Real.sqrt r)/(1-r)) *
      ((analyticOrderNatAt riemannXi z.val.val : ℝ)/z.val.val.im^2) =
      ((analyticOrderNatAt riemannXi z.val.val : ℝ)*(1+r*Real.sqrt r)) /
        ((1-r)*z.val.val.im^2) := by
    rw [div_mul_div_comm, mul_comm (1+r*Real.sqrt r)]
  rw [e]
  exact div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg _)) hpos
    (mul_le_mul_of_nonneg_left hD hd.le)

theorem boxSum_le_of_lowSpectrum (hRH : RiemannHypothesis) {r x T u P W : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 1 ≤ r*x) (hx' : 1 ≤ x)
    (hu : 5/2 ≤ u) (hT : 0 < T)
    (hP : P ≤ ∑' z : Low T, poisson u z.val)
    (hW : (∑' z : Low T, boxTerm r x z.val).re ≤ W) :
    (∑' z : XiZero, boxTerm r x z).re ≤
      W + ((1+r*Real.sqrt r)/(1-r)) * ((1+(u/T)^2)/u) *
        (Real.log (u/(2*Real.pi))/2 + 7/3/u - P) := by
  let K := (1+r*Real.sqrt r)/(1-r)
  have hK : 0 ≤ K := by positivity
  obtain ⟨hs, hR⟩ := reciprocalTail hRH hu hT hP
  have ht : Summable (fun z : High T => ‖boxTerm r x z.val‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (boxTerm_tail hRH hr hr1 hT) (hs.mul_left K)
  have hbound := (Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm ht)
  have hh := ht.tsum_le_tsum (fun z => boxTerm_tail hRH hr hr1 hT z) (hs.mul_left K)
  rw [tsum_mul_left] at hh
  have htail := hbound.trans (hh.trans (mul_le_mul_of_nonneg_left hR hK))
  have hsplit := (boxTerm_summable hRH hr hr1 hx hx').tsum_subtype_add_tsum_subtype_compl
    {z : XiZero | |z.val.im| ≤ T}
  let E : {z : XiZero // ¬ |z.val.im| ≤ T} ≃ High T :=
    Equiv.subtypeEquivRight (fun _ => not_le)
  have hEq := E.tsum_eq (fun z : High T => boxTerm r x z.val)
  change (∑' z : {z : XiZero // ¬ |z.val.im| ≤ T}, boxTerm r x z.val) =
      ∑' z : High T, boxTerm r x z.val at hEq
  change (∑' z : Low T, boxTerm r x z.val) +
      (∑' z : {z : XiZero // ¬ |z.val.im| ≤ T}, boxTerm r x z.val) = _ at hsplit
  rw [hEq] at hsplit
  rw [← hsplit, Complex.add_re]
  linarith only [hW, htail]

theorem deficit_of_lowSpectrum (hRH : RiemannHypothesis) {r x T u P W : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hx : 1 ≤ r*x) (hx' : 1 ≤ x)
    (hu : 5/2 ≤ u) (hT : 0 < T)
    (hP : P ≤ ∑' z : Low T, poisson u z.val)
    (hW : (∑' z : Low T, boxTerm r x z.val).re ≤ W) :
    x - Chebyshev.psi x ≤ (1-r)*x/2 + Real.log (2*Real.pi) +
      Real.sqrt x * (W + ((1+r*Real.sqrt r)/(1-r)) * ((1+(u/T)^2)/u) *
        (Real.log (u/(2*Real.pi))/2 + 7/3/u - P)) + 2/((1-r)*x) :=
  deficit_of_box hRH hr hr1 hx hx'
    (boxSum_le_of_lowSpectrum hRH hr hr1 hx hx' hu hT hP hW)

#print axioms deficit_of_box
#print axioms poisson_lower_of_finset
#print axioms reciprocalTail
#print axioms boxTerm_tail
#print axioms boxSum_le_of_lowSpectrum
#print axioms deficit_of_lowSpectrum

end MertensAdaptive.FixedBox
