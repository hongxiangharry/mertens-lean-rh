module
public import LeftBandAssemble
public import LeftMCBounds
public import LeftLinkBasics
@[expose] public section

namespace MertensFullGrid.LeftCert

open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel MertensFullGrid.Fast
open MertensFullGrid.LeftCoeff
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- For any `w`, `exactMoment` agrees with `signedMoment`. -/
theorem exactMoment_eq_signedMoment (originNum centerNum : ℤ) (p : ℕ) (w : ℕ)
    (b c : ℝ) (hb : b = (originNum : ℝ) / (scale : ℝ)) (hc : c = (centerNum : ℝ) / (scale : ℝ)) :
    exactMoment originNum centerNum p w =
      amplitudePolynomial 0.00000486 (gamma w) 40 *
        unitPhase (gamma w * b) *
        unitPhase (-((2 * LeftCoeff.bin w : ℕ) : ℝ) * Real.pi * c) *
        ((((gamma w - ((2 * LeftCoeff.bin w : ℕ) : ℝ) * Real.pi : ℝ) : ℂ) * I) ^ p / (Nat.factorial p : ℂ)) := by
  unfold exactMoment
  rw [hb, hc]
  have h1 : gamma w * ((originNum : ℝ) / (scale : ℝ)) -
      (LeftCoeff.bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ)) =
      gamma w * ((originNum : ℝ) / (scale : ℝ)) +
      (-((2 * LeftCoeff.bin w : ℕ) : ℝ) * Real.pi * ((centerNum : ℝ) / (scale : ℝ))) := by
    push_cast; ring
  have h2 : gamma w - (LeftCoeff.bin w : ℝ) * (2 * Real.pi) =
      gamma w - ((2 * LeftCoeff.bin w : ℕ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [h1, unitPhase_add, h2]
  ring

/-- Partitioning a flattened list of disjoint-tag buckets by tag `m` recovers the `m`-th bucket's sum. -/
theorem sum_filter_flatten_eq {α β : Type*} [AddCommMonoid β]
    (tag : α → ℕ) (f : α → β) :
    ∀ (buckets : List (ℕ × List α)) (m : ℕ),
      (buckets.map Prod.fst).Nodup →
      (∀ b ∈ buckets, ∀ x ∈ b.2, tag x = b.1) →
      (((buckets.map Prod.snd).flatten.filter (fun x => decide (tag x = m))).map f).sum =
        match buckets.find? (fun b => decide (b.1 = m)) with
        | some b => (b.2.map f).sum
        | none => 0
  | [], _, _, _ => by simp
  | (k, xs) :: rest, m, hnodup, htag => by
    simp only [List.map_cons, List.nodup_cons] at hnodup
    have hxs_tag : ∀ x ∈ xs, tag x = k := fun x hx => htag (k, xs) (by simp) x hx
    have hrest_tag : ∀ b ∈ rest, ∀ x ∈ b.2, tag x = b.1 := fun b hb => htag b (by simp [hb])
    simp only [List.map_cons, List.flatten_cons, List.filter_append, List.map_append, List.sum_append,
      List.find?_cons]
    by_cases hkm : k = m
    · subst hkm
      simp only [decide_true]
      have hxs_filt : xs.filter (fun x => decide (tag x = k)) = xs :=
        List.filter_eq_self.mpr (fun x hx => by simp [hxs_tag x hx])
      have hrest_filt : (rest.map Prod.snd).flatten.filter (fun x => decide (tag x = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_flatten.mp hx with ⟨l, hl, hxl⟩
        rcases List.mem_map.mp hl with ⟨b, hb, rfl⟩
        have hne : b.1 ≠ k := fun heq => hnodup.1 (heq ▸ List.mem_map.mpr ⟨b, hb, rfl⟩)
        have htx : tag x = b.1 := hrest_tag b hb x hxl
        simp [htx, hne]
      rw [hxs_filt, hrest_filt]
      simp
    · simp only [decide_eq_false hkm]
      have hxs_filt : xs.filter (fun x => decide (tag x = m)) = [] :=
        List.filter_eq_nil_iff.mpr (fun x hx => by simp [hxs_tag x hx, hkm])
      rw [hxs_filt]
      simp only [List.map_nil, List.sum_nil, zero_add]
      exact sum_filter_flatten_eq tag f rest m hnodup.2 hrest_tag

/-- Connect a `Finset.filter` sum over `Fin l.length` to a `List.filter` sum over `l`. -/
theorem fin_sum_filter_eq_list_sum {α β : Type*} [AddCommMonoid β]
    (l : List α) (p : α → Bool) (f : α → β) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin l.length => p l[i] = true), f l[i]) =
      ((l.filter p).map f).sum := by
  rw [Finset.sum_filter]
  induction l with
  | nil => simp
  | cons a xs ih =>
    have hsucc : (∑ i : Fin (a :: xs).length, if p (a :: xs)[i] = true then f (a :: xs)[i] else 0) =
        (if p a = true then f a else 0) + (∑ i : Fin xs.length, if p xs[i] = true then f xs[i] else 0) :=
      Fin.sum_univ_succ (fun i : Fin (xs.length + 1) => if p (a :: xs)[i] = true then f (a :: xs)[i] else 0)
    rw [hsucc, ih]
    simp only [List.filter_cons]
    cases hpa : p a <;> simp

/-- If `l.map Prod.fst = List.range n`, then `find? (b.1 = m)` returns `some l[m]` for `m < n`, and `none` otherwise. -/
private theorem find?_of_map_fst_range {α : Type*} (l : List (ℕ × α)) (n : ℕ)
    (hr : l.map Prod.fst = List.range n) (m : ℕ) :
    l.find? (fun b => decide (b.1 = m)) = if hm : m < n then some (l[m]'(by have := congrArg List.length hr; simp at this; omega)) else none := by
  have hlen : l.length = n := by
    have := congrArg List.length hr
    simpa using this
  have hfst : ∀ k (hk : k < l.length), l[k].1 = k := by
    intro k hk
    have h1 := congrArg (fun xs : List ℕ => xs[k]?) hr
    have hk' : k < n := hlen ▸ hk
    simp [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_range hk'] at h1
    exact h1
  by_cases hm : m < n
  · rw [dite_eq_left hm]
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hfst m (by omega)], m, by omega, rfl, ?_⟩
    intro j hj
    simp [hfst j (by omega), Nat.ne_of_lt hj]
  · rw [dite_eq_right hm, List.find?_eq_none]
    intro b hb
    rcases List.getElem_of_mem hb with ⟨k, hk, rfl⟩
    simp [hfst k hk]
    omega

/-- From `allBins` certified with `checkBinFast` and matching `LeftMCTotal.entries`,
every moment `p < 7` has DFT input error `≤ 25 / 10000`. -/
theorem bucket_dft_error_of_certs
    (originNum centerNum : ℤ) (d centerInt : ℕ)
    (hcenter_le : |centerNum| ≤ (scale : ℤ))
    (hcenter_eq : (centerNum : ℝ) / (scale : ℝ) = (centerInt : ℝ) / (2 ^ d : ℕ))
    (hN : 180250 ≤ 2 ^ d)
    (allBins : List (ℕ × List (ℕ × Pair) × List Pair))
    (hbins_idx : allBins.map Prod.fst = List.range 180250)
    (hbins_chk : allBins.all (fun (m, items, ws) => checkBinFast originNum centerNum m items ws) = true)
    (hamp_eq : bucketAmpPairs allBins = LeftMCTotal.entries)
    (fftInput : ℕ → ℕ → ℂ)
    (hinput_eq : ∀ p < 7, ∀ k < 2 ^ d,
      fftInput p k = if k < 180250 then LeftCoeff.value ((allBins.getD k (0, [], [])).2.2.getD p (0, 0)) else 0) :
    let allItems := (allBins.map (fun b => b.2.1)).flatten
    have hlen : allItems.length = LeftMCTotal.entries.length := by
      have h := congrArg List.length hamp_eq
      unfold bucketAmpPairs at h
      simp only [List.length_flatten, List.map_map] at h
      simpa only [allItems, List.length_flatten, List.map_map, Function.comp_def, List.length_map] using h
    let binFn : Fin LeftMCTotal.entries.length → ℕ :=
      fun i => LeftCoeff.bin (allItems[i.val]'(by omega)).1
    (∀ i : Fin LeftMCTotal.entries.length,
      |residualFrequency leftGamma (fun k => 2 * binFn k) i| ≤ 3.142001) ∧
    (∀ p < 7, ∀ j : ℕ,
      ‖radixDFT (2 ^ d) (root d)
          (MertensAdaptive.bucketMoment d binFn
            (signedMoment leftAmp leftGamma (fun k => 2 * binFn k)
              ((originNum : ℝ) / (scale : ℝ)) ((centerInt : ℝ) / (2 ^ d : ℕ)) p)) j -
        radixDFT (2 ^ d) (root d) (fftInput p) j‖ ≤ 25 / 10000) := by
  intro allItems hlen binFn
  have hbins_len : allBins.length = 180250 := by
    have := congrArg List.length hbins_idx
    simpa using this
  have hmap_items : allItems.map (fun item => (gammaCode item.1, item.2)) = LeftMCTotal.entries := by
    rw [← hamp_eq]
    unfold bucketAmpPairs
    dsimp only [allItems]
    rw [List.map_flatten, List.map_map]
    rfl
  have hitem_amp_eq : ∀ item ∈ allItems, ampPoly (gammaCode item.1) = item.2 := by
    intro item hmem
    have hpair : (gammaCode item.1, item.2) ∈ LeftMCTotal.entries := by
      rw [← hmap_items]
      exact List.mem_map.mpr ⟨item, hmem, rfl⟩
    have hchk := List.all_eq_true.mp LeftMCTotal.amp_checked _ hpair
    rw [← ampPolyFast_eq]
    simpa only [beq_iff_eq] using hchk
  have hitem_norm : ∀ item ∈ allItems, ‖amplitudePolynomial 0.00000486 (gamma item.1) 40‖ ≤ 1 / 4 := by
    intro item hmem
    have hpair : (gammaCode item.1, item.2) ∈ LeftMCTotal.entries := by
      rw [← hmap_items]
      exact List.mem_map.mpr ⟨item, hmem, rfl⟩
    rcases List.getElem_of_mem hpair with ⟨idx, hidx, heq⟩
    have hq := all_leftAmp_norm_le_quarter ⟨idx, hidx⟩
    unfold leftAmp leftGamma at hq
    simp only [Fin.getElem_fin] at hq
    have h1 : LeftMCTotal.entries[idx].1 = gammaCode item.1 := by
      simpa using congrArg Prod.fst heq
    rw [h1] at hq
    exact hq
  have hgamma_eq : ∀ i : Fin LeftMCTotal.entries.length,
      gamma (allItems[i.val]'(by omega)).1 = leftGamma i := by
    intro i
    have h1 := congrArg (fun xs : List (ℕ × Pair) => xs[i.val]?) hmap_items
    simp only [List.getElem?_map, List.getElem?_eq_getElem (by omega : i.val < allItems.length),
      List.getElem?_eq_getElem i.isLt, Option.map_some, Option.some.injEq] at h1
    have hg : gammaCode (allItems[i.val]'(by omega)).1 = LeftMCTotal.entries[i].1 := by
      simpa using congrArg Prod.fst h1
    unfold gamma leftGamma
    rw [hg]
  have hall_rowGuard : ∀ item ∈ allItems, LeftCoeff.bin item.1 < 180250 ∧ rowGuard originNum centerNum item.1 = true := by
    intro item hmem
    rcases List.mem_flatten.mp hmem with ⟨l, hl, hxl⟩
    rcases List.mem_map.mp hl with ⟨b, hb, rfl⟩
    have hchk := List.all_eq_true.mp hbins_chk b hb
    have hfg := (checkBinFast_sound hchk).1
    have h1 := List.all_eq_true.mp hfg item hxl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have hrg := h1.2
    unfold rowGuard at hrg
    simp only [decide_eq_true_eq] at hrg
    exact ⟨hrg.2.2.1, h1.2⟩
  constructor
  · intro i
    have hrg := (hall_rowGuard _ (List.getElem_mem (by omega : i.val < allItems.length))).2
    have hres := residual_error originNum centerNum (allItems[i.val]'(by omega)).1 hrg
    have hrg' := hrg
    unfold rowGuard at hrg'
    simp only [decide_eq_true_eq] at hrg'
    have hsp : (0 : ℝ) < scale := by norm_num [scale]
    have habs : |(residualNum (allItems[i.val]'(by omega)).1 : ℝ)| / (scale : ℝ) ≤ 3.142 := by
      have hnat : (residualNum (allItems[i.val]'(by omega)).1).natAbs ≤ 3142000 * scale / 1000000 := hrg'.2.2.2.2.2
      have hle : ((residualNum (allItems[i.val]'(by omega)).1).natAbs : ℝ) ≤
          (3142000 * (scale : ℝ)) / 1000000 := by
        have h1 : ((residualNum (allItems[i.val]'(by omega)).1).natAbs : ℝ) ≤ ((3142000 * scale / 1000000 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have h2 : ((3142000 * scale / 1000000 : ℕ) : ℝ) * 1000000 ≤ (3142000 * scale : ℕ) := by
          exact_mod_cast Nat.div_mul_le_self (3142000 * scale) 1000000
        have h3 : ((3142000 * scale : ℕ) : ℝ) = 3142000 * (scale : ℝ) := by push_cast; rfl
        rw [h3] at h2
        exact h1.trans ((le_div_iff₀ (by norm_num)).2 h2)
      have hcast : |(residualNum (allItems[i.val]'(by omega)).1 : ℝ)| = ((residualNum (allItems[i.val]'(by omega)).1).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
      rw [hcast, div_le_iff₀ hsp]
      linarith only [hle]
    have htri : |gamma (allItems[i.val]'(by omega)).1 - (binFn i : ℝ) * (2 * Real.pi)| ≤ 3.142001 := by
      have hsub := abs_sub_abs_le_abs_sub
        (gamma (allItems[i.val]'(by omega)).1 - (binFn i : ℝ) * (2 * Real.pi))
        ((residualNum (allItems[i.val]'(by omega)).1 : ℝ) / (scale : ℝ))
      rw [abs_div, abs_of_pos hsp] at hsub
      unfold LeftCoeff.residual at hres
      rw [abs_sub_comm] at hres
      dsimp only [binFn] at hsub ⊢
      linarith only [hsub, hres, habs]
    unfold residualFrequency
    rw [← hgamma_eq i]
    have hcast2 : ((2 * binFn i : ℕ) : ℝ) * Real.pi = (binFn i : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hcast2]
    exact htri
  · intro p hp j
    apply dft_input_error j _ _ hN
    · intro k hk1 hk2
      unfold MertensAdaptive.bucketMoment
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt := (hall_rowGuard _ (List.getElem_mem (by omega : i.val < allItems.length))).1
      have hmod : binFn i % 2 ^ d = binFn i := Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hN)
      rw [hmod] at hi
      dsimp only [binFn] at hi
      omega
    · intro k hk1 hk2
      rw [hinput_eq p hp k hk2, if_neg (by omega)]
    · -- Sum over k < 180250
      have hterm : ∀ k ∈ Finset.range 180250,
          ‖MertensAdaptive.bucketMoment d binFn
              (signedMoment leftAmp leftGamma (fun l => 2 * binFn l)
                ((originNum : ℝ) / (scale : ℝ)) ((centerInt : ℝ) / (2 ^ d : ℕ)) p) k -
            fftInput p k‖ ≤
          ((allBins.getD k (0, [], [])).2.1.length : ℝ) * (12 / 10 ^ 10) + 1 / 10 ^ 10 := by
        intro k hk
        have hklt : k < 180250 := Finset.mem_range.mp hk
        have hklen : k < allBins.length := hbins_len ▸ hklt
        rw [hinput_eq p hp k (lt_of_lt_of_le hklt hN), if_pos hklt, norm_sub_rev]
        have hgetD : allBins.getD k (0, [], []) = allBins[k] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hklen]; rfl
        rw [hgetD]
        have hfst_k : allBins[k].1 = k := by
          have h1 := congrArg (fun xs : List ℕ => xs[k]?) hbins_idx
          simp [List.getElem?_map, List.getElem?_eq_getElem hklen, List.getElem?_range hklt] at h1
          exact h1
        have hchk_k := List.all_eq_true.mp hbins_chk allBins[k] (List.getElem_mem hklen)
        have ⟨hfg_k, hmg_k⟩ := checkBinFast_sound hchk_k
        have hbg_k : bucketGuard originNum centerNum k allBins[k].2.1 = true := by
          change bucketFastGuard originNum centerNum allBins[k].1 allBins[k].2.1 = true at hfg_k
          rw [hfst_k] at hfg_k
          exact bucketGuard_of_fast hfg_k (fun item hmem =>
            hitem_amp_eq item (List.mem_flatten.mpr ⟨allBins[k].2.1, List.mem_map.mpr ⟨allBins[k], List.getElem_mem hklen, rfl⟩, hmem⟩))
        have hberr := bucket_error originNum centerNum k p allBins[k].2.1 (allBins[k].2.2.getD p (0, 0))
          hcenter_le hp hbg_k (hmg_k p hp) (fun item hmem =>
            hitem_norm item (List.mem_flatten.mpr ⟨allBins[k].2.1, List.mem_map.mpr ⟨allBins[k], List.getElem_mem hklen, rfl⟩, hmem⟩))
        -- Now show bucketMoment ... k = (allBins[k].2.1.map (fun item => exactMoment ... item.1)).sum
        have hbm_eq : MertensAdaptive.bucketMoment d binFn
              (signedMoment leftAmp leftGamma (fun l => 2 * binFn l)
                ((originNum : ℝ) / (scale : ℝ)) ((centerInt : ℝ) / (2 ^ d : ℕ)) p) k =
            (allBins[k].2.1.map (fun item => exactMoment originNum centerNum p item.1)).sum := by
          unfold MertensAdaptive.bucketMoment
          have hcong :
              (∑ i ∈ Finset.univ.filter (fun i : Fin LeftMCTotal.entries.length => binFn i % 2 ^ d = k),
                signedMoment leftAmp leftGamma (fun l => 2 * binFn l)
                  ((originNum : ℝ) / (scale : ℝ)) ((centerInt : ℝ) / (2 ^ d : ℕ)) p i) =
              (∑ i ∈ Finset.univ.filter (fun i : Fin allItems.length => decide (LeftCoeff.bin allItems[i].1 = k) = true),
                exactMoment originNum centerNum p allItems[i].1) := by
            refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) ?_ ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
              have hlt := (hall_rowGuard _ (List.getElem_mem (by omega : i.val < allItems.length))).1
              have hmod : binFn i % 2 ^ d = binFn i := Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hN)
              rwa [hmod] at hi
            · intro i _ j _ hij
              exact Fin.ext (by simpa using congrArg Fin.val hij)
            · intro j hj
              refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
              have hlt := (hall_rowGuard _ (List.getElem_mem j.isLt)).1
              have hmod : LeftCoeff.bin allItems[j.val].1 % 2 ^ d = LeftCoeff.bin allItems[j.val].1 :=
                Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hN)
              dsimp only [binFn]
              rw [hmod]
              exact hj
            · intro i _
              rw [exactMoment_eq_signedMoment originNum centerNum p _ _ _ rfl hcenter_eq.symm]
              unfold signedMoment leftAmp residualFrequency
              simp only [Fin.getElem_fin, binFn]
              rw [hgamma_eq i]
          rw [hcong, fin_sum_filter_eq_list_sum allItems
            (fun item => decide (LeftCoeff.bin item.1 = k))
            (fun item => exactMoment originNum centerNum p item.1)]
          let buckets2 : List (ℕ × List (ℕ × Pair)) := allBins.map (fun b => (b.1, b.2.1))
          have hallItems2 : allItems = (buckets2.map Prod.snd).flatten := by
            simp [allItems, buckets2, List.map_map, Function.comp_def]
          have hidx2 : buckets2.map Prod.fst = List.range 180250 := by
            simpa [buckets2, List.map_map, Function.comp_def] using hbins_idx
          have hnodup2 : (buckets2.map Prod.fst).Nodup := by
            rw [hidx2]; exact List.nodup_range
          have htag2 : ∀ b ∈ buckets2, ∀ x ∈ b.2, LeftCoeff.bin x.1 = b.1 := by
            intro b hb x hx
            rcases List.mem_map.mp hb with ⟨orig, horig, rfl⟩
            have hchk := List.all_eq_true.mp hbins_chk orig horig
            have hfg := (checkBinFast_sound hchk).1
            have h1 := List.all_eq_true.mp hfg x hx
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            exact h1.1
          rw [hallItems2, sum_filter_flatten_eq (fun item : ℕ × Pair => LeftCoeff.bin item.1)
            (fun item => exactMoment originNum centerNum p item.1) buckets2 k hnodup2 htag2]
          rw [find?_of_map_fst_range buckets2 180250 hidx2 k, dif_pos hklt]
          simp [buckets2]
        rw [hbm_eq]
        exact hberr
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, ← Nat.cast_sum] at hsum
      have htot_len : (∑ k ∈ Finset.range 180250, (allBins.getD k (0, [], [])).2.1.length) = 2001052 := by
        have h1 : (∑ k ∈ Finset.range 180250, (allBins.getD k (0, [], [])).2.1.length) =
            (allBins.map (fun b => b.2.1.length)).sum := by
          have hofFn : List.ofFn (fun k : Fin 180250 => (allBins.getD k.val (0, [], [])).2.1.length) =
              allBins.map (fun b => b.2.1.length) := by
            apply List.ext_getElem
            · simp only [List.length_ofFn, List.length_map, hbins_len]
            · intro k hk1 hk2
              simp only [List.length_ofFn] at hk1
              simp only [List.getElem_ofFn, List.getElem_map, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (by omega : k < allBins.length), Option.getD_some]
          rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn, hofFn]
        rw [h1]
        have h2 : (allBins.map (fun b => b.2.1.length)).sum = allItems.length := by
          simp [allItems, List.length_flatten, List.map_map, Function.comp_def]
        rw [h2, hlen, leftMC_entries_length]
      rw [htot_len] at hsum
      exact hsum.trans (by simpa using total_bucket_budget)

#print axioms exactMoment_eq_signedMoment
#print axioms sum_filter_flatten_eq
#print axioms fin_sum_filter_eq_list_sum
#print axioms bucket_dft_error_of_certs

end MertensFullGrid.LeftCert
