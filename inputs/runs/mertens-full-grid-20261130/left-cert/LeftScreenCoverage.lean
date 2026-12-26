module
public import BracketError
public import TiltedTail
public import ScreenEuler
public import ScreenCoverage
public import ScreenCount
public import TiltedDirectTail
public import LeftTiltPair
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
@[expose] public section

namespace MertensFullGrid.LeftCert

open Complex SchoenfeldRH ButheExactPrimitive MertensZeroReplay MertensFullGrid.TiltedKernel
open MertensAdaptive.FixedBox
open scoped BigOperators

set_option maxHeartbeats 4000000

private theorem log_four_pi_lower : (2.5310242 : ℝ) ≤ Real.log (4 * Real.pi) := by
  let y : ℝ := 12.56637061435
  let z : ℝ := 1 - y / 16
  have hπ : y ≤ 4 * Real.pi := by
    dsimp [y]
    linarith only [Real.pi_gt_d20]
  refine le_trans ?_ (Real.log_le_log (by norm_num [y]) hπ)
  have hz : |z| < 1 := by norm_num [z, y, abs_of_nonneg]
  have hgeom : |z| ^ (12 + 1) / (1 - |z|) ≤ (1 : ℝ) / 10 ^ 8 := by
    norm_num [z, y, abs_of_nonneg]
  have herr := (abs_le.mp ((Real.abs_log_sub_add_sum_range_le hz 12).trans hgeom)).1
  have hy : y = 2 ^ 4 * (1 - z) := by norm_num [z]
  have htwo := (abs_le.mp Real.log_two_near_10).1
  have hn : (2.5310242 : ℝ) ≤ 4 * (0.6931471804 : ℝ) -
      (∑ k ∈ Finset.range 12, z ^ (k + 1) / ((k : ℝ) + 1)) - 1 / 10 ^ 8 := by
    norm_num [z, y, Finset.sum_range_succ]
  rw [hy, Real.log_mul (by positivity) (sub_pos.mpr ((le_abs_self _).trans_lt hz)).ne',
    Real.log_pow]
  norm_num
  linarith only [herr, htwo, hn]

theorem screen_poisson_total (hRH : RiemannHypothesis)
    (hγ : Real.eulerMascheroniConstant ≤ 0.57721571) :
    (∑' z : XiZero, MertensAdaptive.FixedBox.poisson (1 / 2) z) ≤ 0.0230958 := by
  have hs := (hasSum_poisson hRH (β := (1 / 2 : ℝ)) (by norm_num)).tsum_eq
  change (∑' z : XiZero, MertensAdaptive.FixedBox.poisson (1 / 2) z) = _ at hs
  have he : (((1 / 2 + 1 / 2 : ℝ) : ℂ)) = 1 := by norm_num
  rw [he, ← logDeriv_apply, logDeriv_riemannXi_one, Complex.ofReal_re] at hs
  linarith only [hs, hγ, log_four_pi_lower]

def poissonPairUnits (r : Bracket) : ℕ :=
  (4 * 100000000 ^ 2 * 10 ^ 15) / (100000000 ^ 2 + 4 * r.hi ^ 2)

theorem poisson_pair_units_le {r : Bracket} {g : ℝ} (hg : 0 ≤ g)
    (hu : g ≤ r.upper) :
    (poissonPairUnits r : ℝ) / 10 ^ 15 ≤ 1 / (1 / 4 + g ^ 2) := by
  let d : ℕ := 100000000 ^ 2 + 4 * r.hi ^ 2
  have hf : (poissonPairUnits r : ℝ) * (d : ℝ) ≤ (4 * 100000000 ^ 2 * 10 ^ 15 : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self (4 * 100000000 ^ 2 * 10 ^ 15) d
  have hd : (0 : ℝ) < d := by dsimp [d]; positivity
  have hr : 1 / (1 / 4 + r.upper ^ 2) = (4 * 100000000 ^ 2 : ℝ) / (d : ℝ) := by
    rw [Bracket.upper_eq]
    have hpos : (0 : ℝ) < 1 / 4 + ((r.hi : ℝ) / 100000000) ^ 2 := by positivity
    field_simp [hpos.ne', hd.ne']
    dsimp [d]
    push_cast
    ring
  have hfloor : (poissonPairUnits r : ℝ) / 10 ^ 15 ≤ 1 / (1 / 4 + r.upper ^ 2) := by
    rw [hr]
    apply (div_le_div_iff₀ (by positivity) hd).2
    exact hf
  refine hfloor.trans (one_div_le_one_div_of_le (by positivity) ?_)
  linarith only [pow_le_pow_left₀ hg hu 2]

theorem poisson_pair_budget {rows : List Bracket} (C : Certificate rows)
    (hpos : ∀ i : Fin rows.length, 0 ≤ C.ordinate i) :
    (((rows.map poissonPairUnits).sum : ℕ) : ℝ) / 10 ^ 15 ≤
      ∑ i : Fin rows.length, 1 / (1 / 4 + (C.ordinate i) ^ 2) := by
  have hmap : List.ofFn (fun i : Fin rows.length => poissonPairUnits rows[i.val]) =
      rows.map poissonPairUnits := List.ofFn_getElem_eq_map rows _
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin rows.length)))
    (fun i _ => poisson_pair_units_le (hpos i) (C.ordinate_mem i).2.le)
  simpa only [← Finset.sum_div, ← Nat.cast_sum, ← List.sum_ofFn, Fin.getElem_fin, hmap] using h

private theorem xi_order_pos' (z : XiZero) : 1 ≤ analyticOrderNatAt Complex.riemannXi z.val := by
  have htop := Complex.Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero
    (hf := Complex.differentiable_riemannXi) Complex.riemannXi_nontrivial z.val
  have hcast := Nat.cast_analyticOrderNatAt (f := Complex.riemannXi) (z₀ := z.val) htop
  have ha := Complex.differentiable_riemannXi.analyticAt z.val
  by_contra! hz
  have hn : analyticOrderNatAt Complex.riemannXi z.val = 0 := by omega
  rw [hn, Nat.cast_zero] at hcast
  exact (ha.analyticOrderAt_eq_zero.mp hcast.symm) z.property

theorem line_xi_zero' {g : ℝ} (h : riemannZeta (linePoint g) = 0) :
    Complex.riemannXi (linePoint g) = 0 := by
  exact (XiZetaOrder.zero_iff Complex.riemannXi
    (fun _ h0 h1 => Complex.riemannXi_eq_mul_completedRiemannZeta h0 h1) _
    (by simp [linePoint, Complex.mul_re]; norm_num)).mp h

private theorem line_conj' (g : ℝ) : starRingEnd ℂ (linePoint g) = linePoint (-g) := by
  apply Complex.ext <;> simp [linePoint, Complex.mul_re, Complex.mul_im]

noncomputable def signedOrdinate' {rows : List Bracket} (C : Certificate rows)
    (sign : Bool) : Fin rows.length ↪ XiZero where
  toFun i := if sign then ⟨linePoint (C.ordinate i), line_xi_zero' (by
    simpa only [linePoint, mul_comm (Complex.I)] using C.zeta_zero i)⟩
    else ⟨linePoint (-C.ordinate i), line_xi_zero' (by
      rw [← line_conj', riemannZeta_conj, linePoint, mul_comm _ Complex.I, C.zeta_zero i]
      simp)⟩
  inj' := by
    intro i j hh
    apply C.strictMono.injective
    have he := congrArg (fun (z : XiZero) => z.val.im) hh
    cases sign <;> simpa [linePoint, Complex.mul_im] using he

theorem screen_poisson_no_missing_500 {ι : Type*} [DecidableEq ι] (Z S : Finset ι)
    (g : ι → ℝ) (m : ι → ℕ) (hSZ : S ⊆ Z)
    (hpos : ∀ i ∈ S, 1 ≤ m i)
    (hZ : (∑ i ∈ Z, (m i : ℝ) * ((1 / 2) / (1 / 4 + (g i) ^ 2))) ≤ 0.0230958)
    (hS : (0.02309386 : ℝ) ≤ ∑ i ∈ S, (1 / 2) / (1 / 4 + (g i) ^ 2)) :
    ∀ i ∈ Z, |g i| ≤ 500 → m i = if i ∈ S then 1 else 0 := by
  let w (i : ι) : ℝ := (1 / 2) / (1 / 4 + (g i) ^ 2)
  let picked (i : ι) : ℕ := if i ∈ S then 1 else 0
  let missing (i : ι) : ℕ := m i - picked i
  have hd (i : ι) : missing i + picked i = m i := by
    apply Nat.sub_add_cancel
    by_cases hi : i ∈ S
    · simpa [picked, hi] using hpos i hi
    · simp [picked, hi]
  have hf : Z.filter (fun i => i ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hi => ⟨hSZ hi, hi⟩⟩
  have hsel : (∑ i ∈ Z, (picked i : ℝ) * w i) = ∑ i ∈ S, w i := by
    rw [← hf, Finset.sum_filter]
    simp only [picked, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  have hsum : (∑ i ∈ Z, (missing i : ℝ) * w i) + (∑ i ∈ S, w i) =
      ∑ i ∈ Z, (m i : ℝ) * w i := by
    rw [← hsel, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_mul, ← Nat.cast_add, hd]
  have hrem : (∑ i ∈ Z, (missing i : ℝ) * w i) ≤ 0.00000194 := by
    change (∑ i ∈ S, w i) ≥ 0.02309386 at hS
    change (∑ i ∈ Z, (m i : ℝ) * w i) ≤ 0.0230958 at hZ
    linarith only [hS, hZ, hsum]
  intro i hi hg
  change m i = picked i
  by_contra hne
  have hm : (1 : ℝ) ≤ (missing i : ℝ) := by
    exact_mod_cast (show 1 ≤ missing i by have := hd i; omega)
  have hg2 : (g i) ^ 2 ≤ (500 : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hg 2
  have hw : (0.00000194 : ℝ) < w i := by
    dsimp [w]
    apply (lt_div_iff₀ (by positivity)).2
    nlinarith only [hg2]
  have hp : w i ≤ (missing i : ℝ) * w i := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm (le_of_lt (by linarith only [hw]))
  have hterm : (missing i : ℝ) * w i ≤ ∑ j ∈ Z, (missing j : ℝ) * w j :=
    Finset.single_le_sum (f := fun j => (missing j : ℝ) * w j)
      (fun j _ => by dsimp [w]; positivity) hi
  exact (not_lt_of_ge ((hp.trans hterm).trans hrem)) hw

theorem screen_covered_through_500 (hRH : RiemannHypothesis)
    (hγ : Real.eulerMascheroniConstant ≤ 0.57721571)
    {rows : List Bracket} (C : Certificate rows)
    (hMass : (0.02309386 : ℝ) ≤ ∑ i : Fin rows.length, 1 / (1 / 4 + (C.ordinate i) ^ 2))
    (z : XiZero) (hz : |z.val.im| ≤ 500) :
    (∃ sign i, signedOrdinate' C sign i = z) ∧ analyticOrderNatAt Complex.riemannXi z.val = 1 := by
  classical
  let pos := (Finset.univ : Finset (Fin rows.length)).map (signedOrdinate' C true)
  let neg := (Finset.univ : Finset (Fin rows.length)).map (signedOrdinate' C false)
  let S := pos ∪ neg
  let w (a : XiZero) : ℝ := (1 / 2) / (1 / 4 + a.val.im ^ 2)
  have hdisj : Disjoint pos neg := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp ha
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp hb
    have he := congrArg (fun (z : XiZero) => z.val.im) (hi.trans hj.symm)
    simp [signedOrdinate', linePoint] at he
    linarith only [he, C.ordinate_pos i, C.ordinate_pos j]
  have hw : ∑ a ∈ S, w a = ∑ i : Fin rows.length, 1 / (1 / 4 + (C.ordinate i) ^ 2) := by
    unfold S pos neg
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp [w, signedOrdinate', linePoint]
    ring
  let Z := insert z S
  have hsub : S ⊆ Z := Finset.subset_insert _ _
  have ht := (hasSum_poisson hRH (β := 1 / 2) (by norm_num)).summable.sum_le_tsum Z
    (fun a _ => by positivity)
  have hzMass : (∑ a ∈ Z, (analyticOrderNatAt Complex.riemannXi a.val : ℝ) * w a) ≤ 0.0230958 := by
    have hc : ((1 / 2 : ℝ) ^ 2) = 1 / 4 := by norm_num
    simpa only [w, MertensAdaptive.FixedBox.poisson, hc] using
      ht.trans (screen_poisson_total hRH hγ)
  have hm := screen_poisson_no_missing_500 Z S (fun a => a.val.im)
    (fun a => analyticOrderNatAt Complex.riemannXi a.val) hsub (fun a _ => xi_order_pos' a)
    hzMass (hw.symm ▸ hMass) z (Finset.mem_insert_self _ _) hz
  have hmem : z ∈ S := by
    by_contra hn
    simp [hn] at hm
    have := xi_order_pos' z
    omega
  refine ⟨?_, by simpa [hmem] using hm⟩
  rcases Finset.mem_union.mp hmem with hp | hn
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp
    exact ⟨true, i, hi⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hn
    exact ⟨false, i, hi⟩

/-- Connect the full low-spectrum tilted sum (`|Im ρ| ≤ screenHeight`) to the 2,001,052
certified positive ordinates plus the `14 / 500` missing-zero allowance. -/
theorem left_low_sum_le_selected (hRH : RiemannHypothesis)
    (hγ : Real.eulerMascheroniConstant ≤ 0.57721571)
    {rows : List Bracket} (C : Certificate rows)
    (hlen : 2001052 ≤ rows.length)
    (hhi : ∀ i : Fin rows.length, C.ordinate i ≤ Cutoff1240000.screenHeight)
    (hMass : (0.02309386 : ℝ) ≤ ∑ i : Fin rows.length, 1 / (1 / 4 + (C.ordinate i) ^ 2))
    {x : ℝ} :
    (∑' z : Low Cutoff1240000.screenHeight,
        tiltedTerm Cutoff1240000.width x z.val).re ≤
      (∑ i : Fin rows.length,
        pairedValue Cutoff1240000.width (Real.log x) (C.ordinate i)).re + 14 / 500 := by
  classical
  obtain ⟨Z, hZ, hZcount⟩ := screen_positive_count
  have hP := screen_poisson_total hRH hγ
  rw [low_tiltedTerm_re_eq_paired_sum hRH hP Z hZ]
  let f : Fin rows.length → ℂ := fun i => linePoint (C.ordinate i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply C.strictMono.injective
    have := congrArg Complex.im hij
    simpa [f, linePoint] using this
  let S : Finset ℂ := Finset.univ.image f
  have hSZ : S ⊆ Z := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨i, _, rfl⟩
    refine (hZ _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [f, linePoint]
    · simp [f, linePoint]; norm_num
    · simpa [f, linePoint] using C.ordinate_pos i
    · simpa [f, linePoint] using hhi i
    · simpa [f, linePoint, mul_comm Complex.I] using C.zeta_zero i
  have hScard : 2001052 ≤ S.card := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    exact hlen
  have hpos : ∀ s ∈ S, 1 ≤ analyticOrderNatAt riemannZeta s := by
    intro s hs
    have hz : s ∈ Z := hSZ hs
    have hmem := (hZ s).mp hz
    have hxi : Complex.riemannXi s = 0 :=
      (XiZetaOrder.zero_iff Complex.riemannXi
        (fun _ h0 h1 => Complex.riemannXi_eq_mul_completedRiemannZeta h0 h1) s ⟨hmem.1, hmem.2.1⟩).mp hmem.2.2.2.2
    have hord := XiZetaOrder.order_eq Complex.riemannXi
      (fun _ h0 h1 => Complex.riemannXi_eq_mul_completedRiemannZeta h0 h1)
      Complex.differentiable_riemannXi s ⟨hmem.1, hmem.2.1⟩
    rw [hord]
    exact xi_order_pos' ⟨s, hxi⟩
  have hlow : ∀ s ∈ Z, s.im < 500 →
      analyticOrderNatAt riemannZeta s = if s ∈ S then 1 else 0 := by
    intro s hs hlt
    have hmem := (hZ s).mp hs
    have hxi : Complex.riemannXi s = 0 :=
      (XiZetaOrder.zero_iff Complex.riemannXi
        (fun _ h0 h1 => Complex.riemannXi_eq_mul_completedRiemannZeta h0 h1) s ⟨hmem.1, hmem.2.1⟩).mp hmem.2.2.2.2
    have hord := XiZetaOrder.order_eq Complex.riemannXi
      (fun _ h0 h1 => Complex.riemannXi_eq_mul_completedRiemannZeta h0 h1)
      Complex.differentiable_riemannXi s ⟨hmem.1, hmem.2.1⟩
    have habs : |s.im| ≤ 500 := by
      rw [abs_of_pos hmem.2.2.1]
      exact hlt.le
    obtain ⟨⟨sign, i, hsign⟩, h1⟩ := screen_covered_through_500 hRH hγ C hMass ⟨s, hxi⟩ habs
    have htrue : sign = true := by
      cases sign with
      | true => rfl
      | false =>
        have him := congrArg (fun (w : XiZero) => w.val.im) hsign
        simp [signedOrdinate', linePoint] at him
        linarith [hmem.2.2.1, C.ordinate_pos i]
    subst htrue
    have hs_eq : f i = s := by
      have := congrArg Subtype.val hsign
      simpa [signedOrdinate', f] using this
    have hsS : s ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hs_eq⟩
    simp only [hsS, ite_true]
    rw [hord]
    exact h1
  have hcov := screen_sum_of_selected (width := Cutoff1240000.width) (H := 500)
    Z S Complex.im (analyticOrderNatAt riemannZeta) (Real.log x)
    (by norm_num [Cutoff1240000.width]) (by norm_num)
    hSZ hScard hZcount hpos hlow
  have hSsum : (∑ s ∈ S, pairedValue Cutoff1240000.width (Real.log x) s.im) =
      ∑ i : Fin rows.length, pairedValue Cutoff1240000.width (Real.log x) (C.ordinate i) := by
    rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [f, linePoint]
  rw [hSsum] at hcov
  exact hcov

#print axioms screen_poisson_total
#print axioms poisson_pair_budget
#print axioms screen_covered_through_500
#print axioms left_low_sum_le_selected

end MertensFullGrid.LeftCert
