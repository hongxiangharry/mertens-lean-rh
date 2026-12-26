import TiltedCountTail

namespace MertensFullGrid.TiltedKernel

open Complex MeasureTheory Set Filter Topology SchoenfeldRH ButheExactPrimitive
open MertensAdaptive.FixedBox
open scoped BigOperators

namespace Cutoff1240000

def height : ℝ := 1240000
def width : ℝ := 486e-8

private theorem log_ten_upper : Real.log 10 ≤ 2.302586 := by
  rw [Real.log_ten_eq]
  linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem log_height_upper : Real.log height ≤ 14.1 := by
  change Real.log (1240000 : ℝ) ≤ _
  rw [show (1240000 : ℝ) = 1.24 * 10^6 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1.24 by norm_num)
  norm_num at h ⊢
  linarith only [h, log_ten_upper]

theorem log_height_scaled_upper : Real.log (height/(2*Real.pi)) ≤ 12.207 := by
  have h : height/(2*Real.pi) ≤ 200000 := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold height
    linarith only [Real.pi_gt_d4]
  have hh := Real.log_le_log (by unfold height; positivity) h
  rw [show (200000 : ℝ) = 2 * 10^5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at hh
  norm_num at hh
  linarith only [hh, Real.log_two_lt_d9, log_ten_upper]

private noncomputable def powerCap (n : ℕ) : ℝ :=
  1/height^(n-1) / 3.1415 * (12.207/((n:ℝ)-1)+1/((n:ℝ)-1)^2) +
      1/height^n*((4/5)*14.1+20+(2/5)/(n:ℝ))

private theorem finite_powCap (F : Finset (High height)) {n : ℕ} (hn : 2 ≤ n) :
    (∑ z ∈ F, (analyticOrderNatAt riemannXi z.val.val : ℝ) / |z.val.val.im|^n) ≤ powerCap n := by
  let emb : High height ↪ XiZero := Function.Embedding.subtype _
  have h := finite_power_tail (F.map emb) (p := (n:ℝ)) (T := height)
    (by exact_mod_cast (show 1 < n by omega)) (by norm_num [height]) (by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨z, _, rfl⟩ := hz
      exact z.property)
  rw [Finset.sum_map] at h
  have ht0 : 0 ≤ height := by norm_num [height]
  have ht := fun (z : High height) => Real.rpow_neg (abs_nonneg z.val.val.im) (n:ℝ)
  simp only [emb, Function.Embedding.subtype_apply, ht, Real.rpow_natCast, div_eq_mul_inv] at h ⊢
  have he : 1-(n:ℝ) = -((n-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [he, Real.rpow_neg ht0, Real.rpow_natCast, Real.rpow_neg ht0, Real.rpow_natCast] at h
  refine h.trans ?_
  unfold powerCap
  have hp : 0 < (n:ℝ)-1 := by
    have hn' : (1 : ℝ) < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hlog : 0 ≤ Real.log (height/(2*Real.pi)) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (by positivity)).mpr
    unfold height
    linarith only [Real.pi_lt_four]
  have hl : 0 ≤ Real.log height := Real.log_nonneg (by norm_num [height])
  simp only [div_eq_mul_inv, one_mul] at hlog ⊢
  gcongr <;> first | exact Real.pi_gt_d4.le | exact log_height_upper | simpa only [div_eq_mul_inv] using log_height_scaled_upper

theorem tail_norm (hRH : RiemannHypothesis) (x : ℝ) :
    Summable (fun z : High height => ‖tiltedTerm width x z.val‖) ∧
    (∑' z : High height, ‖tiltedTerm width x z.val‖) ≤ 0.854 := by
  have hfin (F : Finset (High height)) : (∑ z ∈ F, ‖tiltedTerm width x z.val‖) ≤ 0.854 := by
    let k (z : High height) (n : ℕ) : ℝ :=
      (analyticOrderNatAt riemannXi z.val.val : ℝ) / |z.val.val.im|^n
    calc
      _ ≤ ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val.val : ℝ) * envelope width |z.val.val.im| := by
        apply Finset.sum_le_sum
        intro z _
        apply tiltedTerm_le hRH (by norm_num [width]) (by norm_num [width])
        have hh := z.property
        norm_num [height, width] at hh ⊢
        linarith only [hh]
      _ = ∑ z ∈ F, ((12/width^2)*k z 3 + (24/width^3)*k z 4 +
          (36/width^4)*k z 5 + (120/width^5)*k z 6) := by
        apply Finset.sum_congr rfl
        intro z _
        have hz : 0 < |z.val.val.im| := (by norm_num [height] : 0 < height).trans z.property
        unfold k envelope
        field_simp [show width ≠ 0 by norm_num [width], hz.ne']
      _ ≤ (12/width^2)*powerCap 3 + (24/width^3)*powerCap 4 +
          (36/width^4)*powerCap 5 + (120/width^5)*powerCap 6 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h := fun n (hn : 2 ≤ n) => finite_powCap F hn
        gcongr <;> first
          | exact h 3 (by decide)
          | exact h 4 (by decide)
          | exact h 5 (by decide)
          | exact h 6 (by decide)
          | norm_num [width]
      _ ≤ 0.854 := by norm_num [powerCap, height, width]
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin⟩

/-- The cutoff bound propagates any certified bound on the finite signed spectrum. -/
theorem signed_sum_bound (hRH : RiemannHypothesis) {x W : ℝ} (hx : 10^12 ≤ x)
    (hW : (∑' z : Low height, tiltedTerm width x z.val).re ≤ W) :
    (∑' z, tiltedTerm width x z).re ≤ W + 0.854 := by
  have hsum : Summable (tiltedTerm width x) := (tiltedSeries_integral hRH (firstBand_path hx)
    (by norm_num : (0:ℝ) < 486e-8) (by linarith : 0 < x)).1
  obtain ⟨hs_high, hR⟩ := tail_norm hRH x
  have htail : (∑' z : High height, tiltedTerm width x z.val).re ≤ 0.854 :=
    (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hs_high).trans hR)
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl {z : XiZero | |z.val.im| ≤ height}
  let E : {z : XiZero // ¬ |z.val.im| ≤ height} ≃ High height :=
    Equiv.subtypeEquivRight (fun _ => not_le)
  have hEq := E.tsum_eq (fun z : High height => tiltedTerm width x z.val)
  change (∑' z : {z : XiZero // ¬ |z.val.im| ≤ height}, tiltedTerm width x z.val) =
    (∑' z : High height, tiltedTerm width x z.val) at hEq
  change (∑' z : Low height, tiltedTerm width x z.val) +
    (∑' z : {z : XiZero // ¬ |z.val.im| ≤ height}, tiltedTerm width x z.val) = _ at hsplit
  rw [hEq] at hsplit
  rw [← hsplit, Complex.add_re]
  linarith only [hW, htail]

/-- The finite signed spectrum is the only remaining left input at this cutoff. -/
theorem psi_bound_of_signed (hRH : RiemannHypothesis) {x : ℝ} (hx : 10^12 ≤ x)
    (hW : (∑' z : Low height, tiltedTerm width x z.val).re ≤ 1) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x :=
  firstBand_fromSignedSum hRH hx ((signed_sum_bound hRH hx hW).trans (by norm_num))

end Cutoff1240000

#print axioms Cutoff1240000.tail_norm
#print axioms Cutoff1240000.signed_sum_bound
#print axioms Cutoff1240000.psi_bound_of_signed

end MertensFullGrid.TiltedKernel
