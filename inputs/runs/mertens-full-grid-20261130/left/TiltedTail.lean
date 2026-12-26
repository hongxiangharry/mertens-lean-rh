import TiltedKernel
import FixedBoxSpectrum

/-! The envelope applied to the actual zeros of the Riemann Xi function. -/

namespace MertensFullGrid.TiltedKernel

open Complex MeasureTheory SchoenfeldRH ButheExactPrimitive MertensFiniteZeroScore

noncomputable def tiltedTerm (width x : ℝ) (z : XiZero) : ℂ :=
  ((analyticOrderNatAt riemannXi z.val : ℂ) / z.val) * phase x z.val.im *
    (∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ)*Complex.exp (-(width : ℂ)*z.val*v))

noncomputable def envelope (width t : ℝ) : ℝ :=
  (12/(width*t)^2 + 24/(width*t)^3 + 36/(width*t)^4 + 120/(width*t)^5) / t

theorem tiltedTerm_le (hRH : RiemannHypothesis) {width x : ℝ}
    (hw : 0 < width) (hw' : width ≤ 1/3) (z : XiZero)
    (hz : 4 ≤ width*|z.val.im|) :
    ‖tiltedTerm width x z‖ ≤ (analyticOrderNatAt riemannXi z.val : ℝ) *
      envelope width |z.val.im| := by
  have hγ : 0 < |z.val.im| := by
    by_contra! e
    have hh := mul_nonpos_of_nonneg_of_nonpos hw.le e
    linarith
  have hρ := Complex.abs_im_le_norm z.val
  let a := (width : ℂ)*z.val
  have haRe : a.re = width/2 := by
    simp [a, Complex.mul_re, riemannXi_zero_re_of_RH hRH z.property]
    ring
  have haNorm : ‖a‖ = width * ‖z.val‖ := by
    simp [a, abs_of_pos hw]
  have hγa : width * |z.val.im| ≤ ‖a‖ := by
    rw [haNorm]
    exact mul_le_mul_of_nonneg_left hρ hw.le
  have hE := transform_tail a (by rw [haRe]; positivity) (by rw [haRe]; linarith) (hz.trans hγa)
  have hE' : ‖∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ)*Complex.exp (-a*v)‖ ≤
      12/(width*|z.val.im|)^2 + 24/(width*|z.val.im|)^3 +
        36/(width*|z.val.im|)^4 + 120/(width*|z.val.im|)^5 := by
    refine hE.trans ?_
    gcongr
  have hphase : ‖phase x z.val.im‖ = 1 := by simp [phase, Complex.norm_exp]
  unfold tiltedTerm envelope
  rw [norm_mul, norm_mul, hphase, mul_one, norm_div, Complex.norm_natCast]
  have hI : (∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ)*Complex.exp (-(width : ℂ)*z.val*v)) =
      ∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ)*Complex.exp (-(a*v)) := by
    apply intervalIntegral.integral_congr
    intro v hv
    simp only [a, neg_mul]
  rw [hI, div_mul_eq_mul_div, mul_div_assoc]
  simp only [neg_mul] at hE' ⊢
  gcongr

noncomputable def tailFactor (width height : ℝ) : ℝ :=
  12/(width^2*height) + 24/(width^3*height^2) +
    36/(width^4*height^3) + 120/(width^5*height^4)

private theorem envelope_le_factor {width T t : ℝ} (hw : 0 < width) (hT : 0 < T) (h : T ≤ t) :
    envelope width t ≤ tailFactor width T / t^2 := by
  have ht := hT.trans_le h
  have he : envelope width t = tailFactor width t / t^2 := by
    unfold envelope tailFactor
    field_simp [hw.ne', ht.ne']
  rw [he]
  unfold tailFactor
  gcongr

/-- Bound the entire high part using the same subtractable Poisson sum as
the rectangle kernel. Only the normalized low wave needs oscillatory data. -/
theorem tiltedTail_le_poisson (hRH : RiemannHypothesis) {width x u T P : ℝ}
    (hw : 0 < width) (hw' : width ≤ 1/3) (hu : 5/2 ≤ u) (hT : 0 < T)
    (hscaled : 4 ≤ width*T)
    (hP : P ≤ ∑' z : MertensAdaptive.FixedBox.Low T, MertensAdaptive.FixedBox.poisson u z.val) :
    Summable (fun z : MertensAdaptive.FixedBox.High T => tiltedTerm width x z.val) ∧
    (∑' z : MertensAdaptive.FixedBox.High T, ‖tiltedTerm width x z.val‖) ≤
      tailFactor width T * (((1+(u/T)^2)/u) *
        (Real.log (u/(2*Real.pi))/2 + 7/3/u - P)) := by
  have hF : 0 ≤ tailFactor width T := by unfold tailFactor; positivity
  obtain ⟨hs, hsum⟩ := MertensAdaptive.FixedBox.reciprocalTail hRH hu hT hP
  have hpoint (z : MertensAdaptive.FixedBox.High T) : ‖tiltedTerm width x z.val‖ ≤
      tailFactor width T * ((analyticOrderNatAt riemannXi z.val.val : ℝ)/z.val.val.im^2) := by
    have hz := z.property.le
    have hm : 4 ≤ width*|z.val.val.im| := hscaled.trans (mul_le_mul_of_nonneg_left hz hw.le)
    refine (tiltedTerm_le hRH (x := x) hw hw' z.val hm).trans ?_
    rw [← sq_abs, ← mul_div_assoc, mul_comm (tailFactor width T), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (envelope_le_factor hw hT hz) (Nat.cast_nonneg _)
  have hc := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint (hs.mul_left _)
  refine ⟨hc.of_norm, (hc.tsum_le_tsum hpoint (hs.mul_left _)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hsum hF

open MertensAdaptive.FixedBox in
/-- Reduce the signed real part of the whole wave to a signed finite-height
bound and a separate nonoscillatory Poisson lower bound. -/
theorem tiltedSum_le_of_lowSpectrum (hRH : RiemannHypothesis) {width x u T P W : ℝ}
    (hw : 0 < width) (hw' : width ≤ 1/3) (hu : 5/2 ≤ u) (hT : 0 < T)
    (hscaled : 4 ≤ width*T) (hs : Summable (tiltedTerm width x))
    (hP : P ≤ ∑' z : Low T, poisson u z.val)
    (hW : (∑' z : Low T, tiltedTerm width x z.val).re ≤ W) :
    (∑' z, tiltedTerm width x z).re ≤ W + tailFactor width T * (((1+(u/T)^2)/u) *
      (Real.log (u/(2*Real.pi))/2 + 7/3/u - P)) := by
  obtain ⟨hs_high, hR⟩ := tiltedTail_le_poisson hRH (x := x) hw hw' hu hT hscaled hP
  have htail := ((Complex.re_le_norm _).trans (norm_tsum_le_tsum_norm hs_high.norm)).trans hR
  have hsplit := hs.tsum_subtype_add_tsum_subtype_compl {z : XiZero | |z.val.im| ≤ T}
  let E : {z : XiZero // ¬ |z.val.im| ≤ T} ≃ High T :=
    Equiv.subtypeEquivRight (fun _ => not_le)
  have hEq := E.tsum_eq (fun z : High T => tiltedTerm width x z.val)
  change (∑' z : {z : XiZero // ¬ |z.val.im| ≤ T}, tiltedTerm width x z.val) =
      ∑' z : High T, tiltedTerm width x z.val at hEq
  change (∑' z : Low T, tiltedTerm width x z.val) +
      (∑' z : {z : XiZero // ¬ |z.val.im| ≤ T}, tiltedTerm width x z.val) = _ at hsplit
  rw [hEq] at hsplit
  rw [← hsplit, Complex.add_re]
  linarith only [hW, htail]

/-- A usable scalar budget for the left interval. The integral enclosure is an
explicit input, incorporating the finite signed wave, high tail and remaining
arithmetic terms. The same bound works above the first endpoint. -/
theorem firstBand_of_enclosed_average {x : ℝ} (hx : 10^12 ≤ x)
    (havg : x*(∫ v : ℝ in (0 : ℝ)..1, weight v * Real.exp (-(486e-8 : ℝ)*v)) -
        (Real.sqrt x * 1.855 + 8) ≤
      ∫ v : ℝ in (0 : ℝ)..1, weight v * Chebyshev.psi (x * Real.exp (-(486e-8 : ℝ)*v))) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  exact budget_of_common_x Chebyshev.psi_mono (width := 486e-8) (lowRoot := 1000000)
    (by linarith) (by norm_num) (by norm_num) (by norm_num at hx ⊢; exact hx)
    (by norm_num) (by norm_num) havg (by norm_num)

#print axioms tiltedTerm_le
#print axioms tiltedTail_le_poisson
#print axioms tiltedSum_le_of_lowSpectrum
#print axioms firstBand_of_enclosed_average

end MertensFullGrid.TiltedKernel
