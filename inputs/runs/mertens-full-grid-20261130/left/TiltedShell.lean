import TiltedNumericTail

namespace MertensFullGrid.TiltedKernel.Cutoff1240000

open Complex MeasureTheory Set Filter Topology SchoenfeldRH ButheExactPrimitive
open MertensAdaptive.FixedBox
open scoped BigOperators

/-- Slightly above the last ordinate of the streamed screening data. -/
def screenHeight : ℝ := 1132490.659

private theorem countMain_deriv {t : ℝ} (ht : 0 < t) :
    HasDerivAt countMain (Real.log (t/(2*Real.pi))/(2*Real.pi)) t := by
  have hd : 0 < 2*Real.pi := by positivity
  have h := (hasDerivAt_id' t).div_const (2*Real.pi)
  have hl := (Real.hasDerivAt_log (div_pos ht hd).ne').comp t h
  convert ((h.mul (hl.sub_const 1)).add_const (7/8)) using 1
  · rfl
  · dsimp
    field_simp [ht.ne', hd.ne']
    ring

private theorem countMain_difference :
    countMain height-countMain screenHeight ≤
      (height-screenHeight)*(12.207/(2*3.1415)) := by
  have hd (t : ℝ) (ht : t ∈ Icc screenHeight height) :
      HasDerivAt (fun t => (12.207/(2*3.1415))*t-countMain t)
        ((12.207/(2*3.1415))-Real.log (t/(2*Real.pi))/(2*Real.pi)) t := by
    have h0 : 0 < t := (by norm_num [screenHeight] : 0 < screenHeight).trans_le ht.1
    change HasDerivAt ((fun y : ℝ => (12.207/(2*3.1415))*y) - countMain) _ t
    simpa only [mul_one] using (((hasDerivAt_id' t).const_mul
      (12.207/(2*3.1415))).sub (countMain_deriv h0))
  have hder (t : ℝ) (ht : t ∈ Icc screenHeight height) :
      Real.log (t/(2*Real.pi))/(2*Real.pi) ≤ 12.207/(2*3.1415) := by
    have ht0 : 0 < t := (by norm_num [screenHeight] : 0 < screenHeight).trans_le ht.1
    have hlog := Real.log_le_log (show 0 < t/(2*Real.pi) by positivity)
      (div_le_div_of_nonneg_right ht.2 (by positivity : 0 ≤ 2*Real.pi))
    have hh : Real.log (t/(2*Real.pi)) ≤ 12.207 :=
      hlog.trans log_height_scaled_upper
    calc
      _ ≤ 12.207/(2*Real.pi) := div_le_div_of_nonneg_right hh (by positivity)
      _ ≤ _ := by gcongr; exact Real.pi_gt_d4.le
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc screenHeight height)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => sub_nonneg.mpr (hder t (interior_subset ht)))
  have h : screenHeight ≤ height := by norm_num [screenHeight, height]
  have h' := hm ⟨le_rfl,h⟩ ⟨h, le_rfl⟩ h
  linarith only [h']

private theorem annulus_cap :
    annulusBound screenHeight height ≤
      (height-screenHeight)*12.207/3.1415+ (4/5)*14.1+20 := by
  have hlog : Real.log screenHeight ≤ 14.1 :=
    (Real.log_le_log (by norm_num [screenHeight]) (by norm_num [screenHeight, height])).trans log_height_upper
  have hm := mul_le_mul_of_nonneg_left countMain_difference (show (0:ℝ) ≤ 2 by norm_num)
  rw [show 2*((height-screenHeight)*(12.207/(2*3.1415))) =
    (height-screenHeight)*12.207/3.1415 by ring] at hm
  unfold annulusBound countError
  linarith only [log_height_upper, hlog, hm]

abbrev Shell := {z : XiZero // screenHeight < |z.val.im| ∧ |z.val.im| ≤ height}

private theorem finite_shell_norm (hRH : RiemannHypothesis) (x : ℝ) (F : Finset Shell) :
    (∑ z ∈ F, ‖tiltedTerm width x z.val‖) ≤ 0.223 := by
  let emb : Shell ↪ XiZero := Function.Embedding.subtype _
  have hc := finite_annulus_count (F.map emb) (T := screenHeight) (t := height) (by norm_num [screenHeight])
    (by norm_num [screenHeight, height]) (by
      intro z hz
      rw [Finset.mem_map] at hz
      obtain ⟨z, _, rfl⟩ := hz
      exact z.property)
  rw [Finset.sum_map] at hc
  have he : 0 ≤ envelope width screenHeight := by
    unfold envelope width screenHeight
    positivity
  calc
    _ ≤ ∑ z ∈ F, (analyticOrderNatAt riemannXi z.val.val : ℝ) * envelope width screenHeight := by
      apply Finset.sum_le_sum
      intro z _
      have hg := z.property.1
      have hz : 4 ≤ width*|z.val.val.im| := by
        have h4 : (4 : ℝ) ≤ width*screenHeight := by norm_num [width, screenHeight]
        exact h4.trans (mul_le_mul_of_nonneg_left hg.le (by norm_num [width]))
      refine (tiltedTerm_le hRH (by norm_num [width]) (by norm_num [width]) z.val hz).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold envelope
      have hp : 0 < width := by norm_num [width]
      have hs : 0 < screenHeight := by norm_num [screenHeight]
      gcongr
    _ ≤ ((height-screenHeight)*12.207/3.1415+(4/5)*14.1+20)*envelope width screenHeight := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (hc.trans annulus_cap) he
    _ ≤ _ := by norm_num [envelope, height, width, screenHeight]

/-- The entire shell above the last screened height is absorbed without
oscillatory data or a list of roots in this shell. -/
theorem shell_norm (hRH : RiemannHypothesis) (x : ℝ) :
    Summable (fun z : Shell => ‖tiltedTerm width x z.val‖) ∧
      (∑' z : Shell, ‖tiltedTerm width x z.val‖) ≤ 0.223 :=
  ⟨summable_of_sum_le (fun _ => norm_nonneg _) (finite_shell_norm hRH x),
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) (finite_shell_norm hRH x)⟩

/-- The part outside the streamed interval contributes at most the shell allowance. -/
theorem screened_sum_bound (hRH : RiemannHypothesis) {x W : ℝ} (hx : 10^12 ≤ x)
    (hW : (∑' z : Low screenHeight, tiltedTerm width x z.val).re ≤ W) :
    (∑' z : Low height, tiltedTerm width x z.val).re ≤ W + 0.223 := by
  have hsum : Summable (tiltedTerm width x) := (tiltedSeries_integral hRH (firstBand_path hx)
    (by norm_num : (0:ℝ) < 486e-8) (by linarith : 0 < x)).1
  have hl := hsum.subtype (fun z : XiZero => |z.val.im| ≤ height)
  let S : Set (Low height) := {z | |z.val.val.im| ≤ screenHeight}
  have hs : screenHeight ≤ height := by norm_num [screenHeight, height]
  let E : S ≃ Low screenHeight :=
    { toFun := fun z => ⟨z.val.val, z.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.trans hs⟩, z.property⟩
      left_inv := fun z => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => rfl }
  let E' : (Sᶜ : Set (Low height)) ≃ Shell :=
    { toFun := fun z => ⟨z.val.val, lt_of_not_ge z.property, z.val.property⟩
      invFun := fun z => ⟨⟨z.val, z.property.2⟩, not_le.mpr z.property.1⟩
      left_inv := fun z => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun _ => rfl }
  have hbase := E.tsum_eq (fun z : Low screenHeight => tiltedTerm width x z.val)
  have hshell := E'.tsum_eq (fun z : Shell => tiltedTerm width x z.val)
  have hsplit := hl.tsum_subtype_add_tsum_subtype_compl S
  change (∑' z : S, tiltedTerm width x z.val.val) +
    (∑' z : (Sᶜ : Set (Low height)), tiltedTerm width x z.val.val) =
    (∑' z : Low height, tiltedTerm width x z.val) at hsplit
  change (∑' z : S, tiltedTerm width x z.val.val) =
    (∑' z : Low screenHeight, tiltedTerm width x z.val) at hbase
  change (∑' z : (Sᶜ : Set (Low height)), tiltedTerm width x z.val.val) =
    (∑' z : Shell, tiltedTerm width x z.val) at hshell
  rw [hbase, hshell] at hsplit
  obtain ⟨hsS, hnS⟩ := shell_norm hRH x
  have hn := (Complex.re_le_norm (∑' z : Shell, tiltedTerm width x z.val)).trans
    ((norm_tsum_le_tsum_norm hsS).trans hnS)
  rw [← hsplit, Complex.add_re]
  linarith only [hW, hn]

/-- After the two norm tails, the first band needs only the signed bound
over the zeros below the screened height. -/
theorem psi_bound_of_screened (hRH : RiemannHypothesis) {x : ℝ} (hx : 10^12 ≤ x)
    (hW : (∑' z : Low screenHeight, tiltedTerm width x z.val).re ≤ 0.777) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x :=
  psi_bound_of_signed hRH hx ((screened_sum_bound hRH hx hW).trans (by norm_num))

/-- The wider left band uses the larger budget available above 2·10^12. -/
theorem psi_bound_of_wide_screened (hRH : RiemannHypothesis) {x : ℝ} (hx : 2*10^12 ≤ x)
    (hW : (∑' z : Low screenHeight, tiltedTerm width x z.val).re ≤ 1.18) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  have hx₀ : 10^12 ≤ x := by linarith
  have hr : (1414213 : ℝ)^2 ≤ x := (by norm_num : (1414213 : ℝ)^2 ≤ 2*10^12).trans hx
  have hS := signed_sum_bound hRH hx₀ (screened_sum_bound hRH hx₀ hW)
  exact psi_bound_fromSignedBudget hRH hx₀ (by norm_num) hr hS (by norm_num)

#print axioms shell_norm
#print axioms screened_sum_bound
#print axioms psi_bound_of_screened
#print axioms psi_bound_of_wide_screened

end MertensFullGrid.TiltedKernel.Cutoff1240000
