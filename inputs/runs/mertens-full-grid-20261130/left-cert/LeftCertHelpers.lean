module
public import LeftBandGlue
public import LeftFFTBridge
public import LeftHornerCheck
public import LeftGeometryProof
@[expose] public section

namespace MertensFullGrid.LeftCert

open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel MertensFullGrid.Fast
open MertensFullGrid.LeftCoeff
open scoped BigOperators

set_option maxHeartbeats 4000000

theorem bucketAmpPairs_append (a b : List (Nat × List (Nat × Pair) × List Pair)) :
    bucketAmpPairs (a ++ b) = bucketAmpPairs a ++ bucketAmpPairs b := by
  unfold bucketAmpPairs
  simp only [List.map_append, List.flatten_append]

theorem bucketWitnesses_append (p : Nat) (a b : List (Nat × List (Nat × Pair) × List Pair)) :
    bucketWitnesses p (a ++ b) = bucketWitnesses p a ++ bucketWitnesses p b := by
  unfold bucketWitnesses
  simp only [List.map_append]

theorem range'_concat {s m t n : Nat} (h : s + m = t) :
    List.range' s m ++ List.range' t n = List.range' s (m + n) := by
  subst h
  simpa using (List.range'_append (s := s) (m := m) (n := n) (step := 1))

theorem list_slice_eq_of_prefix_suffix {α : Type*} (L M R : List α) (off off_inner cnt : Nat)
    (h0 : L.length + off_inner = off) (h2 : off_inner + cnt ≤ M.length) :
    ((L ++ M ++ R).drop off).take cnt = (M.drop off_inner).take cnt := by
  subst h0
  rw [List.append_assoc, List.drop_append]
  have hL : L.drop (L.length + off_inner) = [] := List.drop_eq_nil_of_le (Nat.le_add_right _ _)
  rw [hL, List.nil_append, show L.length + off_inner - L.length = off_inner by omega, List.drop_append]
  rw [List.take_append_of_le_length]
  rw [List.length_drop]
  omega

theorem list_slice_eq_of_prefix {α : Type*} (L M : List α) (off off_inner cnt : Nat)
    (h0 : L.length + off_inner = off) :
    ((L ++ M).drop off).take cnt = (M.drop off_inner).take cnt := by
  subst h0
  rw [List.drop_append, List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append,
    show L.length + off_inner - L.length = off_inner by omega]

theorem list_slice_eq_of_suffix {α : Type*} (M R : List α) (off cnt : Nat)
    (h2 : off + cnt ≤ M.length) :
    ((M ++ R).drop off).take cnt = (M.drop off).take cnt := by
  rw [List.drop_append, List.take_append_of_le_length]
  rw [List.length_drop]
  omega

theorem list_take_drop_fuse {α : Type*} (xs : List α) (a b c : Nat) :
    (xs.drop a).take b ++ (xs.drop (a + b)).take c = (xs.drop a).take (b + c) := by
  rw [List.take_add, List.drop_drop]

theorem asFixed_value_eq_leftCoeff_value (p : Pair) :
    (asFixed p).value (2 ^ 60) = LeftCoeff.value p := by
  apply Complex.ext
  · simp [asFixed, Fixed.value, LeftCoeff.value, scale]
  · simp [asFixed, Fixed.value, LeftCoeff.value, scale]

private theorem getElem_flatten_uniform {α : Type*} (rows : List (List α)) (w : Nat)
    (hw : ∀ r ∈ rows, r.length = w) (y x : Nat) (hy : y < rows.length) (hx : x < w) :
    (rows.flatten)[x + w * y]'(by
      have hlen : rows.flatten.length = rows.length * w := by
        rw [List.length_flatten]
        have hmap : rows.map List.length = List.replicate rows.length w := by
          apply List.ext_getElem
          · simp
          · intro i hi1 _
            have hi' : i < rows.length := by simpa using hi1
            simpa using hw rows[i] (List.getElem_mem hi')
        rw [hmap, List.sum_replicate, smul_eq_mul]
      rw [hlen]
      have h1 : (y + 1) * w ≤ rows.length * w := Nat.mul_le_mul_right w hy
      have h2 : (y + 1) * w = w * y + w := by ring
      omega) = (rows[y]'hy)[x]'(by rw [hw rows[y] (List.getElem_mem hy)]; exact hx) := by
  induction rows generalizing y with
  | nil => simp at hy
  | cons hd tl ih =>
    have hhd : hd.length = w := hw hd (by simp)
    have htl : ∀ r ∈ tl, r.length = w := fun r hr => hw r (by simp [hr])
    cases y with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by omega)]
    | succ y' =>
      simp only [List.flatten_cons, List.getElem_cons_succ]
      have hge : hd.length ≤ x + w * (y' + 1) := by
        rw [hhd, Nat.mul_succ]; omega
      rw [List.getElem_append_right hge]
      have hsub : x + w * (y' + 1) - hd.length = x + w * y' := by
        rw [hhd, Nat.mul_succ]; omega
      simp only [hsub]
      exact ih htl y' (by simpa using hy)

theorem fftInput_eq_of_flatten
    (g : Geometry) (width numNonzero p : Nat) (cols : List ColumnData)
    (allBins : List (Nat × List (Nat × Pair) × List Pair))
    (hgW : g.width = width)
    (hcols_len : cols.length = width)
    (hcols_chk : cols.all (ColumnData.check g) = true)
    (hbins_len : allBins.length = 180250)
    (hnum_lo : 180250 ≤ numNonzero * width)
    (hnum_hi : numNonzero ≤ width)
    (htail : cols.all (fun c => (c.input.drop numNonzero).all (fun w => Fast.unpack w == (0, 0))) = true)
    (hflat : ((List.range numNonzero).map (fun y => cols.map (fun c => Fast.unpack (c.input.getD y 0)))).flatten =
      bucketWitnesses p allBins ++ List.replicate (numNonzero * width - 180250) (0, 0)) :
    ∀ k < width * width,
      (leftFixedInput width cols k).value (2 ^ 60) =
        if k < 180250 then LeftCoeff.value ((allBins.getD k (0, [], [])).2.2.getD p (0, 0)) else 0 := by
  have hwpos : 0 < width := by
    by_contra h0
    have : width = 0 := by omega
    subst this
    omega
  intro k hk
  have hx : k % width < width := Nat.mod_lt k hwpos
  have hy : k / width < width := by
    rw [Nat.div_lt_iff_lt_mul hwpos]
    exact hk
  have hx_cols : k % width < cols.length := hcols_len ▸ hx
  have hc_chk : cols[k % width].check g = true :=
    List.all_eq_true.mp hcols_chk _ (List.getElem_mem hx_cols)
  have hc_inlen : cols[k % width].input.length = width := by
    have := (ColumnData.sound hc_chk).1
    simpa [hgW] using this
  have hcol_getD : cols.getD (k % width) default = cols[k % width] :=
    List.getD_eq_getElem cols default hx_cols
  have hhy_in : k / width < cols[k % width].input.length := by omega
  have hunpack_eq : Fast.unpack ((cols.getD (k % width) default).input.getD (k / width) zeroWord) =
      Fast.unpack (cols[k % width].input[k / width]) := by
    rw [hcol_getD, List.getD_eq_getElem _ _ hhy_in]
  unfold leftFixedInput
  rw [hunpack_eq]
  by_cases hy_nz : k / width < numNonzero
  · -- k = (k % width) + width * (k / width) < numNonzero * width
    let rows := (List.range numNonzero).map (fun y => cols.map (fun c => Fast.unpack (c.input.getD y 0)))
    have hrows_len : rows.length = numNonzero := by simp [rows]
    have hrows_w : ∀ r ∈ rows, r.length = width := by
      intro r hr
      rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
      simp [hcols_len]
    have hk_eq : k % width + width * (k / width) = k := by
      have := Nat.div_add_mod k width
      omega
    have hk_lt_nw : k < numNonzero * width := by
      have h1 : (k / width + 1) * width ≤ numNonzero * width := Nat.mul_le_mul_right width hy_nz
      have h2 : (k / width + 1) * width = width * (k / width) + width := by ring
      omega
    have hk_lt_rhs : k < (bucketWitnesses p allBins ++ List.replicate (numNonzero * width - 180250) (0, 0)).length := by
      simp [bucketWitnesses, hbins_len]
      omega
    have hget := getElem_flatten_uniform rows width hrows_w (k / width) (k % width) (by omega) hx
    have hlhs_eq : (rows[k / width]'(by omega))[k % width]'(by
        rw [hrows_w _ (List.getElem_mem _)]; exact hx) =
        Fast.unpack (cols[k % width].input[k / width]) := by
      simp only [rows, List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem _ _ hhy_in]
    have hflat_get : (rows.flatten)[k]'(by
        have hlen := congrArg List.length hflat
        rw [hlen]; exact hk_lt_rhs) =
        (bucketWitnesses p allBins ++ List.replicate (numNonzero * width - 180250) (0, 0))[k]'hk_lt_rhs := by
      congr 1
    have hpair_eq : Fast.unpack (cols[k % width].input[k / width]) =
        (bucketWitnesses p allBins ++ List.replicate (numNonzero * width - 180250) (0, 0))[k]'hk_lt_rhs := by
      rw [← hlhs_eq, ← hget]
      simpa only [hk_eq] using hflat_get
    rw [hpair_eq]
    by_cases hk180 : k < 180250
    · rw [if_pos hk180]
      have hbw_len : (bucketWitnesses p allBins).length = 180250 := by
        simp [bucketWitnesses, hbins_len]
      rw [List.getElem_append_left (by omega)]
      simp only [bucketWitnesses, List.getElem_map]
      rw [asFixed_value_eq_leftCoeff_value, List.getD_eq_getElem allBins (0, [], []) (by omega)]
    · rw [if_neg hk180]
      have hbw_len : (bucketWitnesses p allBins).length = 180250 := by
        simp [bucketWitnesses, hbins_len]
      rw [List.getElem_append_right (by omega), List.getElem_replicate]
      apply Complex.ext <;> simp [asFixed, Fixed.value]
  · -- k / width ≥ numNonzero => k ≥ 180250 and tail_zero gives (0, 0)
    have hk_ge : 180250 ≤ k := by
      have h1 : numNonzero * width ≤ (k / width) * width := Nat.mul_le_mul_right width (by omega)
      have h2 : (k / width) * width = width * (k / width) := Nat.mul_comm _ _
      have h3 : k % width + width * (k / width) = k := by
        have := Nat.div_add_mod k width
        omega
      omega
    rw [if_neg (by omega : ¬ k < 180250)]
    have hctail := List.all_eq_true.mp htail _ (List.getElem_mem hx_cols)
    have hidx_drop : k / width - numNonzero < (cols[k % width].input.drop numNonzero).length := by
      rw [List.length_drop, hc_inlen]; omega
    have hmem_drop := List.getElem_mem hidx_drop
    have hzero := List.all_eq_true.mp hctail _ hmem_drop
    simp only [beq_iff_eq, List.getElem_drop] at hzero
    have hadd : numNonzero + (k / width - numNonzero) = k / width := by omega
    simp only [hadd] at hzero
    rw [hzero]
    apply Complex.ext <;> simp [asFixed, Fixed.value]

/-- Single-point signedWave upper bound at a single grid index `j` (for bridging band endpoints). -/
theorem point_signedWave_upper
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℂ) (g : ι → ℝ) (bin : ι → ℕ)
    (d centerInt j : ℕ)
    (b : ℝ) (cap : ℤ)
    (fftInput : ℕ → ℕ → ℂ) (center : ℕ → ℂ) (ref : ℕ → ℤ)
    {vMax R massCap bucketErr fftErr : ℝ}
    (hvMax : 0 ≤ vMax) (hv1 : vMax ≤ 1)
    (hR : 0 ≤ R) (hRcap : R < 8)
    (hberr : 0 ≤ bucketErr) (hferr : 0 ≤ fftErr)
    (hvBound : |((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)| ≤ vMax)
    (hres : ∀ i, |residualFrequency g (fun k => 2 * bin k) i| * vMax ≤ R)
    (hmass : (∑ i, ‖a i‖) ≤ massCap)
    (hbucket : ∀ p < 7,
      ‖radixDFT (2 ^ d) (root d)
          (MertensAdaptive.bucketMoment d bin
            (signedMoment a g (fun k => 2 * bin k) b ((centerInt : ℝ) / (2 ^ d : ℕ)) p)) j -
        radixDFT (2 ^ d) (root d) (fftInput p) j‖ ≤ bucketErr)
    (hfft : ∀ p < 7, ‖radixDFT (2 ^ d) (root d) (fftInput p) j - center p‖ ≤ fftErr)
    (href : ∀ p < 7, (center p).re = (ref p : ℝ) / (2 ^ 60 : ℕ))
    (hhorner : hornerInt (2 ^ d) ((j : ℤ) - (centerInt : ℤ)) 7 ref ≤ cap) :
    signedWave a g (b + ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)) ≤
      (cap : ℝ) / (2 ^ 60 : ℕ) + (7 : ℝ) / (2 ^ 60 : ℕ) +
      (∑ p ∈ Finset.range 7, vMax ^ p * (bucketErr + fftErr)) +
      massCap * ((R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / 8)) := by
  let c : ℝ := (centerInt : ℝ) / (2 ^ d : ℕ)
  have hv_eq : gridOffset (d + 1) j - c = ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) := by
    rw [gridOffset_succ_eq]
    dsimp [c]
    ring
  have hv_int : ((((j : ℤ) - (centerInt : ℤ) : ℤ) : ℝ) / (2 ^ d : ℕ)) =
      ((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ) := by
    push_cast
    rfl
  have hv_le : |gridOffset (d + 1) j - c| ≤ vMax := by
    rw [hv_eq]
    exact hvBound
  have hscreen := screen_signed_wave_grid a g bin b c d j 7 center
    (fun _ => bucketErr + fftErr) hR (by norm_num; linarith)
    (fun i => by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)).trans (hres i))
    (fun p hp => by
      have h1 := hbucket p hp
      have h2 := hfft p hp
      exact (norm_sub_le_norm_sub_add_norm_sub _ (radixDFT (2 ^ d) (root d) (fftInput p) j) _).trans
        (add_le_add h1 h2))
  dsimp only at hscreen
  rw [hv_eq] at hscreen
  have hhorner_real := real_horner_upper
    (n := 2 ^ d) (s := 2 ^ 60) (by positivity) (by positivity)
    ((j : ℤ) - (centerInt : ℤ)) cap 7 ref center
    (by rw [hv_int]; exact hvBound.trans hv1)
    (fun p hp => href p hp)
    hhorner
  rw [hv_int] at hhorner_real
  have herr_sum : (∑ p ∈ Finset.range 7, |((j : ℝ) - (centerInt : ℝ)) / (2 ^ d : ℕ)| ^ p * (bucketErr + fftErr)) ≤
      ∑ p ∈ Finset.range 7, vMax ^ p * (bucketErr + fftErr) := by
    refine Finset.sum_le_sum fun p _ => ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hvBound p)
      (add_nonneg hberr hferr)
  have htail_nonneg : 0 ≤ (R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / 8) := by
    have h1 : 0 < 1 - R / 8 := by linarith
    have h2 : 0 ≤ R ^ 7 := pow_nonneg hR 7
    have h3 : 0 ≤ (Nat.factorial 7 : ℝ) := Nat.cast_nonneg _
    exact div_nonneg (div_nonneg h2 h3) h1.le
  have htail_le : (∑ i, ‖a i‖) * ((R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / ((7 : ℕ) + 1 : ℝ))) ≤
      massCap * ((R ^ 7 / (Nat.factorial 7 : ℝ)) / (1 - R / 8)) := by
    have h71 : ((7 : ℕ) + 1 : ℝ) = 8 := by norm_num
    rw [h71]
    exact mul_le_mul_of_nonneg_right hmass htail_nonneg
  norm_num only [Nat.cast_ofNat] at hhorner_real hscreen ⊢
  linarith only [hscreen, hhorner_real, herr_sum, htail_le]

#print axioms bucketAmpPairs_append
#print axioms bucketWitnesses_append
#print axioms list_slice_eq_of_prefix_suffix
#print axioms list_take_drop_fuse
#print axioms fftInput_eq_of_flatten
#print axioms point_signedWave_upper

end MertensFullGrid.LeftCert
