import TiltedShell
import ScreenCountConstants

namespace MertensFullGrid.TiltedKernel.Cutoff1240000

open Complex SchoenfeldRH ButheExactPrimitive MertensAdaptive.FixedBox
open scoped BigOperators

/-- Integrate the count envelope from the screened height directly. Splitting
the old shell and tail loses variation of the envelope across the shell. -/
private noncomputable def screenPowerCap (n : ℕ) : ℝ :=
  1/screenHeight^(n-1) / 3.1415 * (12.1020529/((n:ℝ)-1)+1/((n:ℝ)-1)^2) +
      1/screenHeight^n*((4/5)*14.1+20+(2/5)/(n:ℝ))

private theorem finite_screenPowCap (F : Finset (High screenHeight)) {n : ℕ} (hn : 2 ≤ n) :
    (∑ z ∈ F, (analyticOrderNatAt riemannXi z.val.val : ℝ) / |z.val.val.im|^n) ≤ screenPowerCap n := by
  let emb : High screenHeight ↪ XiZero := Function.Embedding.subtype _
  have h := finite_power_tail (F.map emb) (p := (n:ℝ)) (T := screenHeight)
    (by exact_mod_cast (show 1 < n by omega)) (by norm_num [screenHeight]) (by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨z, _, rfl⟩ := hz
      exact z.property)
  rw [Finset.sum_map] at h
  have ht0 : 0 ≤ screenHeight := by norm_num [screenHeight]
  have ht := fun (z : High screenHeight) => Real.rpow_neg (abs_nonneg z.val.val.im) (n:ℝ)
  simp only [emb, Function.Embedding.subtype_apply, ht, Real.rpow_natCast, div_eq_mul_inv] at h ⊢
  have he : 1-(n:ℝ) = -((n-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
  rw [he, Real.rpow_neg ht0, Real.rpow_natCast, Real.rpow_neg ht0, Real.rpow_natCast] at h
  refine h.trans ?_
  unfold screenPowerCap
  have hp : 0 < (n:ℝ)-1 := by
    have hn' : (1 : ℝ) < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    linarith
  have hlog : 0 ≤ Real.log (screenHeight/(2*Real.pi)) := by
    apply Real.log_nonneg
    apply (le_div_iff₀ (by positivity)).mpr
    unfold screenHeight
    linarith only [Real.pi_lt_four]
  have hl : 0 ≤ Real.log screenHeight := Real.log_nonneg (by norm_num [screenHeight])
  simp only [div_eq_mul_inv, one_mul] at hlog ⊢
  gcongr <;> first
    | exact Real.pi_gt_d4.le
    | exact log_screen
    | simpa only [div_eq_mul_inv, screenHeight] using log_screen_scaled

theorem direct_tail_norm (hRH : RiemannHypothesis) (x : ℝ) :
    Summable (fun z : High screenHeight => ‖tiltedTerm width x z.val‖) ∧
    (∑' z : High screenHeight, ‖tiltedTerm width x z.val‖) ≤ 1.043 := by
  have hfin (F : Finset (High screenHeight)) : (∑ z ∈ F, ‖tiltedTerm width x z.val‖) ≤ 1.043 := by
    let k (z : High screenHeight) (n : ℕ) : ℝ :=
      (analyticOrderNatAt riemannXi z.val.val : ℝ) / |z.val.val.im|^n
    calc
      _ ≤ ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val.val : ℝ) * envelope width |z.val.val.im| := by
        apply Finset.sum_le_sum
        intro z _
        apply tiltedTerm_le hRH (by norm_num [width]) (by norm_num [width])
        have hh := z.property
        norm_num [screenHeight, width] at hh ⊢
        linarith only [hh]
      _ = ∑ z ∈ F, ((12/width^2)*k z 3 + (24/width^3)*k z 4 +
          (36/width^4)*k z 5 + (120/width^5)*k z 6) := by
        apply Finset.sum_congr rfl
        intro z _
        have hz : 0 < |z.val.val.im| := (by norm_num [screenHeight] : 0 < screenHeight).trans z.property
        unfold k envelope
        field_simp [show width ≠ 0 by norm_num [width], hz.ne']
      _ ≤ (12/width^2)*screenPowerCap 3 + (24/width^3)*screenPowerCap 4 +
          (36/width^4)*screenPowerCap 5 + (120/width^5)*screenPowerCap 6 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        have h := fun n (hn : 2 ≤ n) => finite_screenPowCap F hn
        gcongr <;> first
          | exact h 3 (by decide)
          | exact h 4 (by decide)
          | exact h 5 (by decide)
          | exact h 6 (by decide)
          | norm_num [width]
      _ ≤ 1.043 := by norm_num [screenPowerCap, screenHeight, width]
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) hfin,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) hfin⟩

theorem direct_signed_sum_bound (hRH : RiemannHypothesis) {x W : ℝ} (hx : 10^12 ≤ x)
    (hW : (∑' z : Low screenHeight, tiltedTerm width x z.val).re ≤ W) :
    (∑' z, tiltedTerm width x z).re ≤ W + 1.043 := by
  have hsum : Summable (tiltedTerm width x) := (tiltedSeries_integral hRH (firstBand_path hx)
    (by norm_num : (0:ℝ) < 486e-8) (by linarith : 0 < x)).1
  obtain ⟨hs_high, hR⟩ := direct_tail_norm hRH x
  have htail : (∑' z : High screenHeight, tiltedTerm width x z.val).re ≤ 1.043 :=
    (Complex.re_le_norm _).trans ((norm_tsum_le_tsum_norm hs_high).trans hR)
  have hsplit := hsum.tsum_subtype_add_tsum_subtype_compl {z : XiZero | |z.val.im| ≤ screenHeight}
  let E : {z : XiZero // ¬ |z.val.im| ≤ screenHeight} ≃ High screenHeight :=
    Equiv.subtypeEquivRight (fun _ => not_le)
  have hEq := E.tsum_eq (fun z : High screenHeight => tiltedTerm width x z.val)
  change (∑' z : {z : XiZero // ¬ |z.val.im| ≤ screenHeight}, tiltedTerm width x z.val) =
    (∑' z : High screenHeight, tiltedTerm width x z.val) at hEq
  change (∑' z : Low screenHeight, tiltedTerm width x z.val) +
    (∑' z : {z : XiZero // ¬ |z.val.im| ≤ screenHeight}, tiltedTerm width x z.val) = _ at hsplit
  rw [hEq] at hsplit
  rw [← hsplit, Complex.add_re]
  linarith only [hW, htail]

/-- The finite signed spectrum is the only remaining left input at this cutoff. -/
theorem psi_bound_of_direct_screen (hRH : RiemannHypothesis) {x : ℝ} (hx : 10^12 ≤ x)
    (hW : (∑' z : Low screenHeight, tiltedTerm width x z.val).re ≤ 0.812) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x :=
  firstBand_fromSignedSum hRH hx ((direct_signed_sum_bound hRH hx hW).trans (by norm_num))

#print axioms direct_tail_norm
#print axioms psi_bound_of_direct_screen

end MertensFullGrid.TiltedKernel.Cutoff1240000
