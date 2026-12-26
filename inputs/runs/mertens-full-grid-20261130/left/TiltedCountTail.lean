import TiltedSpectrum
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace MertensFullGrid.TiltedKernel

open Complex MeasureTheory Set Filter Topology SchoenfeldRH ButheExactPrimitive
open scoped BigOperators

noncomputable def countMain (t : ℝ) : ℝ :=
  t / (2 * Real.pi) * (Real.log (t / (2 * Real.pi)) - 1) + 7/8

noncomputable def countError (t : ℝ) : ℝ := (1/5)*Real.log t + 5

/-- The count of both signs in an annulus, with explicit endpoint errors. -/
noncomputable def annulusBound (T t : ℝ) : ℝ :=
  2*(countMain t-countMain T+countError t+countError T)

private theorem zetaOrder_conj {w : ℂ} (hw : w ≠ 1) :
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

private theorem orderXi_eq (z : XiZero) :
    analyticOrderNatAt riemannZeta z.val = analyticOrderNatAt riemannXi z.val :=
  XiZetaOrder.order_eq riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    differentiable_riemannXi _ (riemannXi_zero_re_mem z.property)

private theorem zeta_eq_zero (z : XiZero) : riemannZeta z.val = 0 :=
  (XiZetaOrder.zero_iff riemannXi
    (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1) _
    (riemannXi_zero_re_mem z.property)).mpr z.property

theorem existsCount {t : ℝ} (ht : 3 ≤ t) :
    ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ t ∧
        riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - countMain t| ≤ countError t := by
  obtain ⟨Z, hZ, h⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit t ht
  refine ⟨Z, hZ, ?_⟩
  have ht0 : 0 < t := by linarith
  rw [← div_div t (2*Real.pi) (Real.exp 1), Real.log_div
    (show t / (2*Real.pi) ≠ 0 by positivity) (Real.exp_ne_zero _), Real.log_exp] at h
  norm_num [countMain, countError] at h ⊢
  exact h

/-- Both signs are controlled by the positive-height zero count and conjugation.
The Finset may contain any subset of the zeros in the annulus. -/
theorem finite_annulus_count (F : Finset XiZero) {T t : ℝ} (hT : 3 ≤ T) (ht : T ≤ t)
    (hF : ∀ z ∈ F, T < |z.val.im| ∧ |z.val.im| ≤ t) :
    (∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ)) ≤ annulusBound T t := by
  classical
  obtain ⟨A, hA, hAc⟩ := existsCount hT
  obtain ⟨B, hB, hBc⟩ := existsCount (hT.trans ht)
  have hsub : A ⊆ B := by
    intro z hz
    obtain ⟨h0, h1, hip, hit, hzero⟩ := (hA z).mp hz
    exact (hB z).mpr ⟨h0, h1, hip, hit.trans ht, hzero⟩
  let a (z : XiZero) : ℝ := analyticOrderNatAt riemannXi z.val
  let b (z : ℂ) : ℝ := analyticOrderNatAt riemannZeta z
  have hdiff : ∑ z ∈ B \ A, b z ≤ countMain t-countMain T+countError t+countError T := by
    have h := Finset.sum_sdiff (f := b) hsub
    rw [Nat.cast_sum] at hAc hBc
    have hA' := (abs_le.mp hAc).1
    have hB' := (abs_le.mp hBc).2
    change -(countError T) ≤ (∑ z ∈ A, b z) - countMain T at hA'
    change (∑ z ∈ B, b z) - countMain t ≤ countError t at hB'
    linarith only [h, hA', hB']
  let c : ℂ ↪ ℂ := ⟨starRingEnd ℂ, (starRingEnd ℂ).injective⟩
  let v : XiZero ↪ ℂ := Function.Embedding.subtype _
  let Pos := F.filter (fun z => 0 < z.val.im)
  let Neg := F.filter (fun z => ¬ 0 < z.val.im)
  have hPos : ∑ z ∈ Pos, a z ≤ ∑ z ∈ B \ A, b z := by
    have hbound : Pos.map v ⊆ B \ A := by
      intro w hw
      rw [Finset.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨hzF, hzpos⟩ := Finset.mem_filter.mp hz
      obtain ⟨hlo, hhi⟩ := hF z hzF
      rw [abs_of_pos hzpos] at hlo hhi
      obtain ⟨h0,h1⟩ := riemannXi_zero_re_mem z.property
      exact Finset.mem_sdiff.mpr ⟨(hB _).mpr ⟨h0,h1,hzpos,hhi,zeta_eq_zero z⟩,
        fun e => hlo.not_ge ((hA _).mp e).2.2.2.1⟩
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := b) hbound
        (fun w _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_map] at h
    have he : ∑ z ∈ Pos, b (v z) = ∑ z ∈ Pos, a z := by
      apply Finset.sum_congr rfl
      intro z _
      dsimp [a, b, v]
      rw [orderXi_eq]
    rwa [he] at h
  have hNeg : ∑ z ∈ Neg, a z ≤ ∑ z ∈ B \ A, b z := by
    have hbound : Neg.map (v.trans c) ⊆ B \ A := by
      intro w hw
      rw [Finset.mem_map] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨hzF, hnonpos⟩ := Finset.mem_filter.mp hz
      obtain ⟨hlo, hhi⟩ := hF z hzF
      rw [abs_of_nonpos (le_of_not_gt hnonpos)] at hlo hhi
      have hzp : 0 < -z.val.im := by linarith only [hT, hlo]
      obtain ⟨h0,h1⟩ := riemannXi_zero_re_mem z.property
      have hroot : riemannZeta (starRingEnd ℂ z.val) = 0 := by
        simp [riemannZeta_conj, zeta_eq_zero z]
      change (starRingEnd ℂ z.val) ∈ B \ A
      apply Finset.mem_sdiff.mpr
      constructor
      · exact (hB _).mpr ⟨h0,h1,hzp,hhi,hroot⟩
      · exact fun e => hlo.not_ge ((hA _).mp e).2.2.2.1
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := b) hbound
        (fun w _ _ => Nat.cast_nonneg _)
    rw [Finset.sum_map] at h
    have he : ∑ z ∈ Neg, b ((v.trans c) z) = ∑ z ∈ Neg, a z := by
      apply Finset.sum_congr rfl
      intro z _
      have hne : z.val ≠ 1 := by
        intro e
        have hh := (riemannXi_zero_re_mem z.property).2
        simp [e] at hh
      dsimp [a, b, c, v]
      rw [zetaOrder_conj hne, orderXi_eq]
    rwa [he] at h
  change (∑ z ∈ F, a z) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not F (fun z => 0 < z.val.im) a]
  change (∑ z ∈ Pos, a z) + (∑ z ∈ Neg, a z) ≤ _
  unfold annulusBound
  linarith only [hPos, hNeg, hdiff]

private noncomputable def annulusConstant (T : ℝ) : ℝ :=
  -(T / Real.pi) * (Real.log (T / (2 * Real.pi)) - 1) + (2/5)*Real.log T + 20

private theorem annulusBound_eq {T t : ℝ} (ht : 0 < t) :
    annulusBound T t = t * ((1 / Real.pi)*Real.log t +
        (-(Real.log (2 * Real.pi)+1)/Real.pi)) +
      (2/5)*Real.log t + annulusConstant T := by
  unfold annulusBound countMain countError annulusConstant
  rw [Real.log_div ht.ne' (by positivity : (2*Real.pi) ≠ 0)]
  ring

private noncomputable def logPrimitive (q a b t : ℝ) : ℝ :=
  t ^ (-q) * ((a * Real.log t + b) / q + a / q^2)

private theorem logPrimitive_deriv {q a b t : ℝ} (hq : q ≠ 0) (ht : 0 < t) :
    HasDerivAt (logPrimitive q a b)
      (-(t ^ (-q-1) * (a * Real.log t + b))) t := by
  have hpow := Real.hasDerivAt_rpow_const (p := -q) (Or.inl ht.ne')
  have hlog := (((Real.hasDerivAt_log ht.ne').const_mul a).add_const b).div_const q
  convert hpow.mul (hlog.add_const (a/q^2)) using 1
  · rfl
  · rw [Real.rpow_sub_one ht.ne']
    field_simp
    ring

private theorem logPrimitive_tendsto {q : ℝ} (hq : 0 < q) (a b : ℝ) :
    Tendsto (logPrimitive q a b) atTop (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ => t^(-q)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hq
  have hl : Tendsto (fun t : ℝ => Real.log t * t^(-q)) atTop (𝓝 0) := by
    have hh := (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.rpow_neg ht, div_eq_mul_inv]
  have h₁ := (hl.const_mul (a/q)).add (hp.const_mul (b/q + a/q^2))
  simp only [mul_zero, add_zero] at h₁
  apply h₁.congr (fun t => ?_)
  unfold logPrimitive
  ring

private noncomputable def powerPrimitive (p T t : ℝ) : ℝ :=
  p * (logPrimitive (p-1) (1/Real.pi) (-(Real.log (2*Real.pi)+1)/Real.pi) t +
       logPrimitive p (2/5) (annulusConstant T) t)

private noncomputable def powerKernel (p t : ℝ) : ℝ := p * t^(-p-1)

private theorem powerPrimitive_deriv {p T t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    HasDerivAt (powerPrimitive p T) (-(powerKernel p t * annulusBound T t)) t := by
  unfold powerPrimitive
  have h₁ := logPrimitive_deriv (a := 1/Real.pi) (b := -(Real.log (2*Real.pi)+1)/Real.pi)
    (sub_ne_zero.mpr hp.ne') ht
  have h₂ := logPrimitive_deriv (a := 2/5) (b := annulusConstant T)
    (show p ≠ 0 by linarith) ht
  convert (h₁.add h₂).const_mul p using 1
  rw [annulusBound_eq ht]
  have he : -(p-1)-1 = -p := by ring
  rw [he, Real.rpow_sub_one ht.ne']
  unfold powerKernel
  rw [Real.rpow_sub_one ht.ne']
  field_simp
  ring

private theorem powerPrimitive_tendsto {p : ℝ} (hp : 1 < p) (T : ℝ) :
    Tendsto (powerPrimitive p T) atTop (𝓝 0) := by
  have h₁ := logPrimitive_tendsto (sub_pos.mpr hp) (1/Real.pi) (-(Real.log (2*Real.pi)+1)/Real.pi)
  have h₂ := logPrimitive_tendsto (show 0 < p by linarith) (2/5) (annulusConstant T)
  change Tendsto (fun t => p * (logPrimitive (p-1) _ _ t + logPrimitive p _ _ t)) atTop (𝓝 0)
  simpa only [add_zero, mul_zero] using (h₁.add h₂).const_mul p

private theorem powerPrimitive_atCutoff {p T : ℝ} (hp : 1 < p) (hT : 0 < T) :
    powerPrimitive p T T =
      T^(1-p) / Real.pi * (Real.log (T/(2*Real.pi))/(p-1)+1/(p-1)^2) +
      T^(-p)*((4/5)*Real.log T+20+(2/5)/p) := by
  have hp' : p ≠ 0 := by linarith
  have hpp : p-1 ≠ 0 := by linarith
  have he : -(p-1) = 1-p := by ring
  have hpow : T^(1-p) = T*T^(-p) := by
    rw [sub_eq_add_neg, Real.rpow_add hT, Real.rpow_one]
  unfold powerPrimitive logPrimitive annulusConstant
  rw [he, hpow, Real.log_div hT.ne' (by positivity : (2*Real.pi) ≠ 0)]
  field_simp
  ring

private theorem powerBound_integral {p T : ℝ} (hp : 1 < p) (hT : 3 ≤ T) :
    IntegrableOn (fun t : ℝ => powerKernel p t * annulusBound T t) (Ioi T) ∧
      (∫ t in Ioi T, powerKernel p t * annulusBound T t) = powerPrimitive p T T := by
  have hd : ∀ t ∈ Ici T,
      HasDerivAt (fun t => -powerPrimitive p T t) (powerKernel p t * annulusBound T t) t := by
    intro t ht
    have ht0 : 0 < t := by linarith [mem_Ici.mp ht]
    change HasDerivAt (-(powerPrimitive p T)) _ t
    simpa only [neg_neg] using (powerPrimitive_deriv (T := T) hp ht0).neg
  have hn : ∀ t ∈ Ioi T, 0 ≤ powerKernel p t * annulusBound T t := by
    intro t ht
    have hb := finite_annulus_count ∅ hT (mem_Ioi.mp ht).le (by simp)
    simp only [Finset.sum_empty] at hb
    refine mul_nonneg ?_ hb
    unfold powerKernel
    have htp : 0 < t := by linarith [mem_Ioi.mp ht]
    positivity
  have hl : Tendsto (fun t => -powerPrimitive p T t) atTop (𝓝 0) := by
    simpa only [neg_zero] using (powerPrimitive_tendsto hp T).neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg' hd hn hl,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hd hn hl⟩

/-- Partial summation with an exact count difference at both endpoints.
The endpoint subtraction is essential near this cutoff. -/
theorem finite_power_tail (F : Finset XiZero) {p T : ℝ} (hp : 1 < p) (hT : 3 ≤ T)
    (hF : ∀ z ∈ F, T < |z.val.im|) :
    (∑ z ∈ F, (analyticOrderNatAt riemannXi z.val : ℝ) * |z.val.im|^(-p)) ≤
      T^(1-p) / Real.pi * (Real.log (T/(2*Real.pi))/(p-1)+1/(p-1)^2) +
      T^(-p)*((4/5)*Real.log T+20+(2/5)/p) := by
  classical
  let m (z : XiZero) : ℝ := analyticOrderNatAt riemannXi z.val
  let g (z : XiZero) (t : ℝ) := (Ioi |z.val.im|).indicator (fun t => m z * powerKernel p t) t
  have hgi (z : XiZero) (hz : z ∈ F) : Integrable (g z) := by
    have ht : 0 < |z.val.im| := by linarith [hF z hz]
    change Integrable ((Ioi |z.val.im|).indicator (fun t => m z * (p * t^(-p-1))))
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact ((integrableOn_Ioi_rpow_of_lt (show -p-1 < -1 by linarith) ht).const_mul p).const_mul (m z)
  have hval (z : XiZero) (hz : z ∈ F) : ∫ t, g z t = m z * |z.val.im|^(-p) := by
    have ht : 0 < |z.val.im| := by linarith [hF z hz]
    change (∫ t, (Ioi |z.val.im|).indicator (fun t => m z * (p * t^(-p-1))) t) = _
    rw [integral_indicator measurableSet_Ioi, integral_const_mul, integral_const_mul,
      integral_Ioi_rpow_of_lt (show -p-1 < -1 by linarith) ht,
      show -p-1+1 = -p by ring]
    field_simp
  let rhs := (Ioi T).indicator (fun t => powerKernel p t * annulusBound T t)
  have hrhs : Integrable rhs := by
    rw [show rhs = _ from rfl, integrable_indicator_iff measurableSet_Ioi]
    exact (powerBound_integral hp hT).1
  have hpoint (t : ℝ) : (∑ z ∈ F, g z t) ≤ rhs t := by
    by_cases ht : t ∈ Ioi T
    · change (∑ z ∈ F, g z t) ≤ (Ioi T).indicator (fun t => powerKernel p t * annulusBound T t) t
      rw [indicator_of_mem ht]
      have htp : 0 < t := by linarith [mem_Ioi.mp ht]
      have hkn : 0 ≤ powerKernel p t := by unfold powerKernel; positivity
      have hlocal := finite_annulus_count (F.filter (fun z => |z.val.im| < t)) hT
        (mem_Ioi.mp ht).le (fun z hz => ⟨hF z (Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.le⟩)
      calc
        _ = (∑ z ∈ F.filter (fun z => |z.val.im| < t), m z)*powerKernel p t := by
          rw [Finset.sum_mul, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z hz
          by_cases hh : |z.val.im| < t <;> simp [g, hh]
        _ ≤ _ := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hlocal hkn
    · change (∑ z ∈ F, g z t) ≤ (Ioi T).indicator (fun t => powerKernel p t * annulusBound T t) t
      rw [indicator_of_notMem ht]
      refine le_of_eq (Finset.sum_eq_zero (fun z hz => ?_))
      have hh : t ∉ Ioi |z.val.im| := fun h => ht ((hF z hz).trans h)
      exact indicator_of_notMem hh _
  calc
    _ = ∫ t, (∑ z ∈ F, g z t) := by rw [integral_finsetSum F hgi]; exact Finset.sum_congr rfl (fun z hz => (hval z hz).symm)
    _ ≤ ∫ t, rhs t := integral_mono (integrable_finsetSum F hgi) hrhs hpoint
    _ = _ := by
      rw [show rhs = _ from rfl, integral_indicator measurableSet_Ioi, (powerBound_integral hp hT).2,
        powerPrimitive_atCutoff hp (by linarith)]

#print axioms finite_power_tail

#print axioms finite_annulus_count

end MertensFullGrid.TiltedKernel
