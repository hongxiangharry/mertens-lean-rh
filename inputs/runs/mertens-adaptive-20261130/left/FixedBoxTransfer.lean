import FixedBoxSpectrum

/-! A uniform scalar budget for a real interval, without arithmetic endpoint grids. -/

namespace MertensAdaptive.FixedBox

open Complex SchoenfeldRH ButheExactPrimitive

theorem budget_of_uniform_box (hRH : RiemannHypothesis) {r x L R lroot rroot S : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (hL : 1 ≤ L) (hRL : 1 ≤ r*L)
    (hLx : L ≤ x) (hRx : x ≤ R)
    (hlo : 0 < lroot) (hloSq : lroot^2 ≤ L)
    (hhi : 0 ≤ rroot) (hhiSq : R ≤ rroot^2)
    (hS : (∑' z : XiZero, boxTerm r x z).re ≤ S)
    (hbudget : (1-r)*rroot/2 + 7/lroot + S + 2/((1-r)*L*lroot) ≤
      2964e-9*lroot + 0.83865) :
    x - Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  have hx' := hL.trans hLx
  have hx : 1 ≤ r*x := hRL.trans (mul_le_mul_of_nonneg_left hLx hr.le)
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hx0 := hL0.trans_le hLx
  have hs0 := Real.sqrt_pos.mpr hx0
  have hslo := (Real.le_sqrt hlo.le hx0.le).2 (hloSq.trans hLx)
  have hshi := (Real.sqrt_le_left hhi).2 (hRx.trans hhiSq)
  have he := Real.sq_sqrt hx0.le
  have hd := deficit_of_box hRH hr hr1 hx hx' hS
  have hlog : Real.log (2*Real.pi) ≤ 7 := by
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < 2*Real.pi),
      Real.pi_lt_four]
  have hlogDiv : Real.log (2*Real.pi) / Real.sqrt x ≤ 7/lroot :=
    (div_le_div_of_nonneg_right hlog hs0.le).trans
      (div_le_div_of_nonneg_left (by positivity) hlo hslo)
  have hT : 2/((1-r)*x)/Real.sqrt x ≤ 2/((1-r)*L*lroot) := by
    rw [div_div]
    apply div_le_div_of_nonneg_left (by positivity)
      (mul_pos (mul_pos (sub_pos.mpr hr1) hL0) hlo)
    refine mul_le_mul ?_ hslo hlo.le (by positivity)
    exact mul_le_mul_of_nonneg_left hLx (sub_nonneg.mpr hr1.le)
  have hd' := div_le_div_of_nonneg_right hd hs0.le
  have hex : x/Real.sqrt x = Real.sqrt x := by
    exact (div_eq_iff hs0.ne').2 (by nlinarith only [he])
  have hm : (1-r)*x/2/Real.sqrt x = (1-r)*Real.sqrt x/2 := by
    rw [div_right_comm, mul_div_assoc, hex]
  rw [add_div, add_div, add_div, hm, mul_comm (Real.sqrt x) S,
    mul_div_cancel_right₀ _ hs0.ne'] at hd'
  apply (div_le_div_iff_of_pos_right hs0).1
  rw [add_div, mul_div_assoc, hex, mul_div_cancel_right₀ _ hs0.ne']
  have hw := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hshi
    (sub_nonneg.mpr hr1.le)) (by norm_num : (0 : ℝ) ≤ 2)
  linarith only [hd', hw, hlogDiv, hT, hbudget, hslo]

/-- A concrete first dyadic band. Its spectral obligation is a single uniform
bound on a signed ordinary-zeta sum. -/
theorem firstDyadicBand (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 10^12 ≤ x) (hx' : x ≤ 2*10^12)
    (hS : (∑' z : XiZero, boxTerm 0.999998 x z).re ≤ 2.388) :
    x - Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  exact budget_of_uniform_box hRH (L := 10^12) (R := 2*10^12)
    (lroot := 1000000) (rroot := 1414214) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hx hx' (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hS (by norm_num)

/-- The concrete band can also be reduced explicitly to data below a chosen height. -/
theorem firstDyadicBand_fromLow (hRH : RiemannHypothesis) {x T u P W : ℝ}
    (hx : 10^12 ≤ x) (hx' : x ≤ 2*10^12) (hu : 5/2 ≤ u) (hT : 0 < T)
    (hP : P ≤ ∑' z : Low T, poisson u z.val)
    (hW : (∑' z : Low T, boxTerm 0.999998 x z.val).re ≤ W)
    (hguard : W + ((1+0.999998*Real.sqrt 0.999998)/(1-0.999998)) * ((1+(u/T)^2)/u) *
        (Real.log (u/(2*Real.pi))/2 + 7/3/u - P) ≤ 2.388) :
    x - Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  have h := boxSum_le_of_lowSpectrum hRH (r := 0.999998) (by norm_num) (by norm_num)
    (by linarith only [hx]) (by linarith only [hx]) hu hT hP hW
  exact firstDyadicBand hRH hx hx' (h.trans hguard)

#print axioms budget_of_uniform_box
#print axioms firstDyadicBand
#print axioms firstDyadicBand_fromLow

end MertensAdaptive.FixedBox
