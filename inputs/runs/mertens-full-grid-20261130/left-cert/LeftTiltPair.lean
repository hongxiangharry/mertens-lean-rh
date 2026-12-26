module
public import TiltedTail
public import TiltedPair
public import TiltedCountTail
public import ScreenCoverage
@[expose] public section

namespace MertensFullGrid.LeftCert

open Complex MeasureTheory SchoenfeldRH ButheExactPrimitive MertensFiniteZeroScore
open MertensFullGrid.TiltedKernel MertensAdaptive.FixedBox
open scoped BigOperators

set_option maxHeartbeats 4000000

private theorem xi_order_pos (z : XiZero) : 1 ≤ analyticOrderNatAt riemannXi z.val := by
  have htop := Complex.Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero
    (hf := Complex.differentiable_riemannXi) Complex.riemannXi_nontrivial z.val
  have hcast := Nat.cast_analyticOrderNatAt (f := Complex.riemannXi) (z₀ := z.val) htop
  have ha := Complex.differentiable_riemannXi.analyticAt z.val
  by_contra! hz
  have hn : analyticOrderNatAt riemannXi z.val = 0 := by omega
  rw [hn, Nat.cast_zero] at hcast
  exact (ha.analyticOrderAt_eq_zero.mp hcast.symm) z.property

private theorem orderXi_eq' (z : XiZero) :
    analyticOrderNatAt riemannZeta z.val = analyticOrderNatAt riemannXi z.val :=
  XiZetaOrder.order_eq riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    differentiable_riemannXi _ (riemannXi_zero_re_mem z.property)

private theorem zeta_eq_zero' (z : XiZero) : riemannZeta z.val = 0 :=
  (XiZetaOrder.zero_iff riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) _
    (riemannXi_zero_re_mem z.property)).mpr z.property

private theorem zetaOrder_conj' {w : ℂ} (hw : w ≠ 1) :
    analyticOrderNatAt riemannZeta (starRingEnd ℂ w) = analyticOrderNatAt riemannZeta w := by
  let c : ℂ → ℂ := starRingEnd ℂ
  have hd (n : ℕ) : iteratedDeriv n riemannZeta = c ∘ iteratedDeriv n riemannZeta ∘ c := by
    induction n with
    | zero =>
      ext s
      simp [c, riemannZeta_conj]
    | succ n ih =>
      rw [iteratedDeriv_succ, ← deriv_conj_conj]
      exact congrArg deriv ih
  have hd' (n : ℕ) : iteratedDeriv n riemannZeta (c w) = c (iteratedDeriv n riemannZeta w) := by
    have he := congrFun (hd n) (c w)
    simpa [c] using he
  have hw' : c w ≠ 1 := by
    intro h
    apply hw
    have h' := congrArg c h
    simpa [c] using h'
  have ho : analyticOrderAt riemannZeta (c w) = analyticOrderAt riemannZeta w := by
    apply ENat.eq_of_forall_natCast_le_iff
    intro n
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticOn_riemannZeta _ hw'),
      natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (analyticOn_riemannZeta _ hw)]
    simp [hd', c]
  exact congrArg ENat.toNat ho

private theorem xi_zero_conj (z : XiZero) : riemannXi (starRingEnd ℂ z.val) = 0 := by
  have hre := riemannXi_zero_re_mem z.property
  have hre' : 0 < (starRingEnd ℂ z.val).re ∧ (starRingEnd ℂ z.val).re < 1 := by
    simpa using hre
  exact (XiZetaOrder.zero_iff riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) _ hre').mp (by
      rw [riemannZeta_conj, zeta_eq_zero' z, map_zero])

private noncomputable def conjXiZero (z : XiZero) : XiZero :=
  ⟨starRingEnd ℂ z.val, xi_zero_conj z⟩

private theorem xi_zero_im_ne_zero (hRH : RiemannHypothesis)
    (hP : (∑' z : XiZero, poisson (1 / 2) z) ≤ 0.0230958) (z : XiZero) :
    z.val.im ≠ 0 := by
  intro him
  have hs : Summable (poisson (1 / 2)) :=
    (hasSum_poisson hRH (β := (1 / 2 : ℝ)) (by norm_num)).summable
  have hle : poisson (1 / 2) z ≤ ∑' w : XiZero, poisson (1 / 2) w :=
    hs.le_tsum z (fun w _ => by
      unfold poisson
      have : 0 ≤ (1 / 2 : ℝ) := by norm_num
      have : 0 ≤ ((1 / 2 : ℝ) ^ 2 + w.val.im ^ 2) := by positivity
      positivity)
  have hge : (2 : ℝ) ≤ poisson (1 / 2) z := by
    unfold poisson
    rw [him]
    have hord : (1 : ℝ) ≤ analyticOrderNatAt riemannXi z.val := by
      exact_mod_cast xi_order_pos z
    nlinarith
  linarith only [hle, hP, hge]

private theorem tiltedTerm_eq_half_paired (hRH : RiemannHypothesis) {width x : ℝ}
    (z : XiZero) :
    tiltedTerm width x z =
      (analyticOrderNatAt riemannXi z.val : ℂ) *
        ((linePoint z.val.im)⁻¹ * dampedWave width (Real.log x) z.val.im) := by
  set g : ℝ := z.val.im
  have hz : z.val = linePoint g := by
    apply Complex.ext
    · simp [linePoint, g, riemannXi_zero_re_of_RH hRH z.property]
    · simp [linePoint, g]
  unfold tiltedTerm
  rw [dampedWave_as_Laplace]
  have hint :
      (∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ) * Complex.exp (-(width : ℂ) * z.val * v)) =
      (∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ) * Complex.exp (-(width : ℂ) * linePoint g * v)) := by
    rw [hz]
  have hgim : (linePoint g).im = g := by simp [linePoint]
  rw [hint, hz, hgim]
  unfold phase
  simp only [div_eq_mul_inv]
  change ((analyticOrderNatAt riemannXi (linePoint g) : ℂ) * (linePoint g)⁻¹) *
      Complex.exp (((g * Real.log x : ℝ) : ℂ) * I) *
      (∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ) * Complex.exp (-(width : ℂ) * linePoint g * v)) =
    (analyticOrderNatAt riemannXi (linePoint g) : ℂ) *
      ((linePoint g)⁻¹ * (Complex.exp (((g * Real.log x : ℝ) : ℂ) * I) *
        (∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ) * Complex.exp (-(width : ℂ) * linePoint g * v))))
  ring

private theorem conj_tiltedTerm {width x : ℝ} (z : XiZero) :
    starRingEnd ℂ (tiltedTerm width x z) = tiltedTerm width x (conjXiZero z) := by
  have hre := riemannXi_zero_re_mem z.property
  have hne1 : z.val ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [hre.2]
  have hord : analyticOrderNatAt riemannXi (conjXiZero z).val =
      analyticOrderNatAt riemannXi z.val := by
    rw [← orderXi_eq' (conjXiZero z), ← orderXi_eq' z]
    exact zetaOrder_conj' hne1
  have him : (conjXiZero z).val.im = -z.val.im := by simp [conjXiZero]
  unfold tiltedTerm
  rw [hord, him]
  simp only [map_mul, map_div₀, map_natCast, phase]
  have hconj_exp : starRingEnd ℂ (Complex.exp (((z.val.im * Real.log x : ℝ) : ℂ) * I)) =
      Complex.exp ((((-z.val.im) * Real.log x : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_conj]
    congr 1
    simp [Complex.conj_I]
  have hconj_int :
      starRingEnd ℂ (∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ) * Complex.exp (-(width : ℂ) * z.val * v)) =
      ∫ v : ℝ in (0 : ℝ)..1, (weight v : ℂ) * Complex.exp (-(width : ℂ) * (conjXiZero z).val * v) := by
    have hclm : starRingEnd ℂ (∫ v : ℝ in (0 : ℝ)..1,
        (weight v : ℂ) * Complex.exp (-(width : ℂ) * z.val * v)) =
        ∫ v : ℝ in (0 : ℝ)..1,
          starRingEnd ℂ ((weight v : ℂ) * Complex.exp (-(width : ℂ) * z.val * v)) :=
      (Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (by
          have : Continuous (fun v : ℝ => (weight v : ℂ) * Complex.exp (-(width : ℂ) * z.val * v)) := by
            unfold weight; fun_prop
          exact this.intervalIntegrable _ _)).symm
    rw [hclm]
    apply intervalIntegral.integral_congr
    intro v _
    simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, conjXiZero]
  rw [hconj_exp, hconj_int]
  rfl

private theorem pair_re_eq_pairedValue (hRH : RiemannHypothesis) {width x : ℝ} (z : XiZero) :
    (tiltedTerm width x z + tiltedTerm width x (conjXiZero z)).re =
      ((analyticOrderNatAt riemannZeta z.val : ℂ) * pairedValue width (Real.log x) z.val.im).re := by
  rw [← conj_tiltedTerm z, Complex.add_re, Complex.conj_re]
  rw [tiltedTerm_eq_half_paired hRH z, orderXi_eq' z, pairedValue]
  have h : ((analyticOrderNatAt riemannXi z.val : ℂ) *
      ((2 : ℂ) * ((linePoint z.val.im)⁻¹ * dampedWave width (Real.log x) z.val.im))) =
      ((analyticOrderNatAt riemannXi z.val : ℂ) *
        ((linePoint z.val.im)⁻¹ * dampedWave width (Real.log x) z.val.im)) +
      ((analyticOrderNatAt riemannXi z.val : ℂ) *
        ((linePoint z.val.im)⁻¹ * dampedWave width (Real.log x) z.val.im)) := by ring
  rw [h, Complex.add_re]

/-- The real part of the tilted low-spectrum `tsum` over `|Im ρ| ≤ T` equals the finite sum
of `analyticOrderNatAt riemannZeta s * pairedValue width (Real.log x) s.im` over all positive
nontrivial zeros `s ∈ Z`. -/
theorem low_tiltedTerm_re_eq_paired_sum (hRH : RiemannHypothesis) {width x T : ℝ}
    (hP : (∑' z : XiZero, poisson (1 / 2) z) ≤ 0.0230958)
    (Z : Finset ℂ)
    (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) :
    (∑' z : Low T, tiltedTerm width x z.val).re =
      (∑ s ∈ Z, (analyticOrderNatAt riemannZeta s : ℂ) * pairedValue width (Real.log x) s.im).re := by
  classical
  let toXi (s : ℂ) (hs : s ∈ Z) : XiZero :=
    ⟨s, (XiZetaOrder.zero_iff riemannXi
      (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) s
      ⟨((hZ s).mp hs).1, ((hZ s).mp hs).2.1⟩).mp ((hZ s).mp hs).2.2.2.2⟩
  let toLowPos (s : ℂ) (hs : s ∈ Z) : Low T :=
    ⟨toXi s hs, by
      have h := (hZ s).mp hs
      change |s.im| ≤ T
      rw [abs_of_pos h.2.2.1]
      exact h.2.2.2.1⟩
  let toLowNeg (s : ℂ) (hs : s ∈ Z) : Low T :=
    ⟨conjXiZero (toXi s hs), by
      have h := (hZ s).mp hs
      change |(-s.im)| ≤ T
      rw [abs_neg, abs_of_pos h.2.2.1]
      exact h.2.2.2.1⟩
  let Fpos : Finset (Low T) := Z.attach.image (fun s => toLowPos s.1 s.2)
  let Fneg : Finset (Low T) := Z.attach.image (fun s => toLowNeg s.1 s.2)
  have hdisj : Disjoint Fpos Fneg := by
    rw [Finset.disjoint_left]
    intro a ha hb
    rcases Finset.mem_image.mp ha with ⟨s, _, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨t, _, hst⟩
    have him := congrArg (fun (w : Low T) => w.val.val.im) hst
    have hs := ((hZ s.1).mp s.2).2.2.1
    have ht := ((hZ t.1).mp t.2).2.2.1
    simp [toLowPos, toLowNeg, toXi, conjXiZero] at him
    linarith only [hs, ht, him]
  have huniv : ∀ z : Low T, z ∈ Fpos ∪ Fneg := by
    intro z
    have hre := riemannXi_zero_re_mem z.val.property
    have hne := xi_zero_im_ne_zero hRH hP z.val
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · apply Finset.mem_union_right
      have hmem : starRingEnd ℂ z.val.val ∈ Z := (hZ _).mpr ⟨by simpa using hre.1,
        by simpa using hre.2, by simpa using neg_pos.mpr hneg,
        by
          have hz := z.property
          rw [abs_of_neg hneg] at hz
          simpa using hz,
        by rw [riemannZeta_conj, zeta_eq_zero' z.val, map_zero]⟩
      refine Finset.mem_image.mpr ⟨⟨starRingEnd ℂ z.val.val, hmem⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      simp [toLowNeg, toXi, conjXiZero]
    · apply Finset.mem_union_left
      have hmem : z.val.val ∈ Z := (hZ _).mpr ⟨hre.1, hre.2, hpos,
        by
          have hz := z.property
          rwa [abs_of_pos hpos] at hz,
        zeta_eq_zero' z.val⟩
      refine Finset.mem_image.mpr ⟨⟨z.val.val, hmem⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext; apply Subtype.ext
      rfl
  have htsum : (∑' z : Low T, tiltedTerm width x z.val) =
      ∑ z ∈ Fpos ∪ Fneg, tiltedTerm width x z.val :=
    tsum_eq_sum (fun z hz => (hz (huniv z)).elim)
  rw [htsum, Finset.sum_union hdisj]
  have hpos_inj : Set.InjOn (fun s : {s // s ∈ Z} => toLowPos s.1 s.2) (Z.attach : Set _) := by
    intro a _ b _ hab
    apply Subtype.ext
    exact congrArg (fun (w : Low T) => w.val.val) hab
  have hneg_inj : Set.InjOn (fun s : {s // s ∈ Z} => toLowNeg s.1 s.2) (Z.attach : Set _) := by
    intro a _ b _ hab
    apply Subtype.ext
    have h := congrArg (fun (w : Low T) => starRingEnd ℂ w.val.val) hab
    simpa [toLowNeg, toXi, conjXiZero] using h
  rw [Finset.sum_image hpos_inj, Finset.sum_image hneg_inj, ← Finset.sum_add_distrib]
  rw [Complex.re_sum, Complex.re_sum]
  rw [← Finset.sum_attach Z (fun s => ((analyticOrderNatAt riemannZeta s : ℂ) *
    pairedValue width (Real.log x) s.im).re)]
  refine Finset.sum_congr rfl fun s _ => ?_
  simpa [toLowPos, toLowNeg, toXi] using pair_re_eq_pairedValue hRH (width := width) (x := x) (toXi s.1 s.2)

#print axioms low_tiltedTerm_re_eq_paired_sum

end MertensFullGrid.LeftCert
