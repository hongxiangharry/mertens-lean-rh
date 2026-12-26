module
public import FastFFTBridge
public import LeftRowCheck
@[expose] public section

namespace MertensFullGrid.LeftCert

open MertensAdaptive MertensKernel.Phase MertensFullGrid.Fast

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

def adjustedRealOutput (row : RowData) (i : ℕ) : Fixed :=
  ⟨row.reference.getD i 0, (asFixed ((decode row.output).getD i (0,0))).im⟩

noncomputable def firstPassError10 : ℝ :=
  error (2^60) 0 (tableError (2^60) 10) 32 10

noncomputable def secondPassError10 : ℝ :=
  let E := firstPassError10
  let M := 1024*32 + E
  error (2^60) (E + (12600000/(2:ℝ)^60)*M + 2/((2^60 : ℕ) : ℝ))
    (tableError (2^60) 10) (E+M) 10

noncomputable def transformError10 : ℝ :=
  secondPassError10 + ((2:ℝ)^24)/(2:ℝ)^60

theorem transformError10_small : transformError10 ≤ 1/1000 := by
  norm_num [transformError10, secondPassError10, firstPassError10, error, tableError]

noncomputable def firstPassError11 : ℝ :=
  error (2^60) 0 (tableError (2^60) 11) 32 11

noncomputable def secondPassError11 : ℝ :=
  let E := firstPassError11
  let M := 2048*32 + E
  error (2^60) (E + (50300000/(2:ℝ)^60)*M + 2/((2^60 : ℕ) : ℝ))
    (tableError (2^60) 11) (E+M) 11

noncomputable def transformError11 : ℝ :=
  secondPassError11 + ((2:ℝ)^24)/(2:ℝ)^60

theorem transformError11_small : transformError11 ≤ 1/100 := by
  norm_num [transformError11, secondPassError11, firstPassError11, error, tableError]

private theorem column_word_norm (w : ℕ) :
    ‖(asFixed (unpack w)).value (2^60)‖ ≤ (32 : ℝ) := by
  have bound (n : ℕ) (hn : n < 2^65) : |(n : ℝ) - 2^64| ≤ 2^64 := by
    rw [abs_le]
    have h : (n : ℝ) ≤ 2^65 := by exact_mod_cast hn.le
    constructor <;> linarith
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [asFixed, unpack, Fixed.value, Int.cast_sub, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, abs_div,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2^60), ← add_div]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^60)).2
  have a := bound (w % 2^65) (Nat.mod_lt _ (by decide))
  have b := bound (w / 2^65 % 2^65) (Nat.mod_lt _ (by decide))
  norm_num at a b ⊢
  linarith

private theorem decode_norm (ws : List ℕ) (j : ℕ) :
    ‖(asFixed ((decode ws).getD j (0,0))).value (2^60)‖ ≤ (32 : ℝ) := by
  by_cases hj : j < ws.length
  · simp only [decode_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
    exact column_word_norm _
  · have hn : ws[j]? = none := by simp [hj]
    rw [decode_eq, List.getD_eq_getElem?_getD, List.getElem?_map, hn]
    have hz : (asFixed ((Option.map unpack none).getD (0,0))).value (2^60) = 0 := by
      apply Complex.ext <;> simp [asFixed, Fixed.value]
    rw [hz, norm_zero]
    norm_num

private theorem asFixed_column_at (columns : List ColumnData) {x j : ℕ}
    (hx : x < columns.length) :
    ((rowRaw columns j).map asFixed).getD x default =
      asFixed (unpack ((columns.getD x default).output.getD j 0)) := by
  unfold rowRaw
  simp only [decode_eq, List.map_map]
  have hl : x < (columns.map (asFixed ∘ unpack ∘ (fun c : ColumnData => c.output.getD j 0))).length :=
    by simpa using hx
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hx, List.getElem_map]
  rfl

private theorem rowInput_at (g : Geometry) (columns : List ColumnData) {x j : ℕ}
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (hx : x < g.width) (hc : x < columns.length) :
    ((rowInput g columns j).map asFixed).toArray.getD x default =
      ((crossRowAt g.scale g.levels j).getD x default).mul g.scale
        (asFixed (unpack ((columns.getD x default).output.getD j 0))) := by
  unfold rowInput
  rw [asFixed_multiply, asFixed_cross g hs]
  have hw : x < (crossRowAt g.scale g.levels j).length := by
    rw [crossRowAt_length]; exact hx
  have hr : x < ((rowRaw columns j).map asFixed).length := by
    simpa [rowRaw, decode_eq] using hc
  have hz : x < (List.zipWith (Fixed.mul g.scale)
      (crossRowAt g.scale g.levels j) ((rowRaw columns j).map asFixed)).length := by
    simpa [List.length_zipWith, lt_min_iff] using And.intro hw hr
  rw [← asFixed_column_at columns hc, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have hz' : (List.zipWith (Fixed.mul g.scale)
     (crossRowAt g.scale g.levels j) ((rowRaw columns j).map asFixed))[x]? =
      some ((List.zipWith (Fixed.mul g.scale)
       (crossRowAt g.scale g.levels j) ((rowRaw columns j).map asFixed))[x]'hz) := List.getElem?_eq_getElem hz
  rw [hz', Option.getD_some, List.getElem_zipWith,
    List.getD_eq_getElem _ _ hw, List.getD_eq_getElem _ _ hr]

private theorem fixedArray_getD (xs : List Fixed) (j : ℕ) :
    xs.toArray.getD j default = xs.getD j default := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

private theorem dft_norm_uniform {n d j : ℕ} {f : ℕ → ℂ} {M : ℝ}
    (h : ∀ k < n, ‖f k‖ ≤ M) :
    ‖radixDFT n (root d) f j‖ ≤ n*M := by
  unfold radixDFT
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range n, M := by
      refine Finset.sum_le_sum (fun k hk => ?_)
      rw [norm_mul, norm_pow, root_norm, one_pow, mul_one]
      exact h k (Finset.mem_range.mp hk)
    _ = _ := by simp [nsmul_eq_mul]

def zeroWord : ℕ := 2^64 + 2^129

def leftFixedInput (w : ℕ) (columns : List ColumnData) (k : ℕ) : Fixed :=
  asFixed (unpack ((columns.getD (k % w) default).input.getD (k / w) zeroWord))

private theorem leftFixedInput_slice (columns : List ColumnData) {w x y : ℕ}
    (hx : x < w) :
    leftFixedInput w columns (x + w * y) =
      asFixed (unpack ((columns.getD x default).input.getD y zeroWord)) := by
  unfold leftFixedInput
  have hpos : 0 < w := lt_of_le_of_lt (Nat.zero_le x) hx
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left x y hpos, Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem columnOutputAt (c : ColumnData) (g : Geometry)
    (ht : ∀ l < g.levels, (g.twiddle l).map asFixed =
      ((twiddles g.scale g.levels).map Array.toList).getD l [])
    (hc : c.check g = true) {j : ℕ} (hj : j < g.width) :
    (evaluate g.scale g.levels ((decode c.input).map asFixed).toArray).getD j default =
      asFixed (unpack (c.output.getD j 0)) := by
  have h := asFixed_run g ht (decode c.input)
  rw [(ColumnData.sound hc).2.2, evaluateLinear_eq] at h
  have hd := congrArg (fun xs : List Fixed => xs.getD j default) h
  have hl : j < c.output.toList.length := by simpa [(ColumnData.sound hc).2.1] using hj
  simp only [decode_eq, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList] at hd ⊢
  simp only [Array.getD_eq_getD_getElem?] at ⊢
  have hl' : j < c.output.size := by simpa using hl
  rw [Array.getElem?_eq_getElem hl'] at hd ⊢
  simpa using hd.symm

private theorem enclosedLeftDFT (g : Geometry) (columns : List ColumnData) (row : RowData)
    {d crossCap : ℕ} (hd : 0 < d) (hsmall6 : 6 * 2^d ≤ 2^60)
    (hcrossCap : (2^d - 1) * (12 * (2^d - 1) + 2) ≤ crossCap)
    (hcrossSmall : crossCap ≤ 2^60)
    (hscale : g.scale = 2^60) (hlevels : g.levels = d)
    (ht : ∀ l < g.levels, (g.twiddle l).map asFixed =
      ((twiddles g.scale g.levels).map Array.toList).getD l [])
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (hc : columns.length = 2^d)
    (hcols : columns.all (ColumnData.check g) = true)
    (hr : leftRowCheck g columns (2^24) row = true) (hj : row.index < 2^d)
    {i : ℕ} (hi : i < 2^d) (href : i < row.reference.length) :
    ‖radixDFT (2^(2*d)) (root (2*d)) (fun k => (leftFixedInput (2^d) columns k).value (2^60))
      (row.index + 2^d * i) - (adjustedRealOutput row i).value (2^60)‖ ≤
      error (2^60) (error (2^60) 0 (tableError (2^60) d) 32 d +
        ((crossCap : ℝ)/(2:ℝ)^60)*(2^d * 32 + error (2^60) 0 (tableError (2^60) d) 32 d) +
        2/((2^60 : ℕ) : ℝ))
        (tableError (2^60) d)
        (error (2^60) 0 (tableError (2^60) d) 32 d + (2^d * 32 + error (2^60) 0 (tableError (2^60) d) 32 d)) d +
      ((2:ℝ)^24)/(2:ℝ)^60 := by
  let s := (2^60 : ℕ)
  let col (x : ℕ) := asFixed (unpack ((columns.getD x default).output.getD row.index 0))
  let xs := (rowInput g columns row.index).map asFixed
  let tw (x : ℕ) := (crossRowAt s d row.index).getD x default
  let f k := (leftFixedInput (2^d) columns k).value s
  let E := error s 0 (tableError s d) 32 d
  let M := (2^d : ℝ) * 32 + E
  have h32 (k : ℕ) : ‖f k‖ ≤ 32 := by
    unfold f leftFixedInput
    by_cases hy : k / (2^d) < (columns.getD (k % 2^d) default).input.length
    · rw [List.getD_eq_getElem _ _ hy]
      exact column_word_norm _
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hy), Option.getD_none]
      exact column_word_norm zeroWord
  have hc0 (x : ℕ) (hx : x < 2^d) : (columns.getD x default).check g = true := by
    have hx' : x < columns.length := by simpa [hc] using hx
    rw [List.getD_eq_getElem _ _ hx']
    exact List.all_eq_true.mp hcols _ (List.getElem_mem hx')
  have hgW : g.width = 2^d := by simp [Geometry.width, hlevels]
  have hcol (x : ℕ) (hx : x < 2^d) :
      ‖radixDFT (2^d) (root d) (fun y => f (x+2^d*y)) row.index - (col x).value s‖ ≤ E := by
    let a := ((decode (columns.getD x default).input).map asFixed).toArray
    have hy (y : ℕ) : f (x+2^d*y) = (a.getD y default).value s := by
      dsimp [f, a]
      rw [leftFixedInput_slice columns hx, fixedArray_getD]
      simp only [decode_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases hopt : (columns[x]?.getD default).input[y]? with
      | none => apply Complex.ext <;> norm_num [asFixed, unpack, zeroWord, Fixed.value, show (default : Fixed) = ⟨0, 0⟩ from rfl]
      | some w => rfl
    have he : (evaluate s d a).getD row.index default = col x := by
      have hp := columnOutputAt (columns.getD x default) g ht (hc0 x hx) (by simpa [hgW] using hj)
      simpa [hscale, hlevels, s, a, col] using hp
    have hk := evaluate_error (s := s) (d := d) (by decide) (by decide) hsmall6
      a (fun y => f (x+2^d*y)) (ei := 0) (M := 32) (fun y _ => by rw [hy]; simp)
      (fun y _ => h32 _) hj
    rw [he] at hk
    exact hk
  have hcap (x : ℕ) (hx : x < 2^d) : ‖(col x).value s‖ ≤ M := by
    let z := radixDFT (2^d) (root d) (fun y => f (x+2^d*y)) row.index
    have ha : ‖z‖ ≤ ((2^d : ℕ) : ℝ)*32 := dft_norm_uniform (fun k _ => h32 _)
    have hb : ‖(col x).value s-z‖ ≤ E := by simpa [norm_sub_rev] using hcol x hx
    have ht0 := norm_add_le z ((col x).value s-z)
    have he : z + ((col x).value s-z) = (col x).value s := by abel
    rw [he] at ht0
    simpa [M] using ht0.trans (add_le_add ha hb)
  have hx (x : ℕ) (hx : x < 2^d) :
      xs.toArray.getD x default = (tw x).mul s (col x) := by
    have hh := rowInput_at g columns (j := row.index) hs
      (by simpa [hgW] using hx) (by simpa [hc] using hx)
    simpa [xs, tw, col, hscale, hlevels, s] using hh
  have hcross_err : ∀ x < 2^d, ‖root (d+d)^(x*row.index) - (tw x).value s‖ ≤ (crossCap : ℝ)/(2:ℝ)^60 := by
    intro x hx
    have hcr := crossRowAt_error (s := s) (d := d) (by decide) (le_refl _) hd
      (hcrossCap.trans hcrossSmall) hx hj
    rw [show 2*d = d+d by omega] at hcr
    refine hcr.trans ?_
    have hcR : (((2^d-1 : ℕ)*(12*(2^d-1)+2) : ℕ) : ℝ) ≤ crossCap := by exact_mod_cast hcrossCap
    have hpow1 : (1 : ℕ) ≤ 2^d := one_le_pow₀ (by decide)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hpow1] at hcR
    have hsR : (s : ℝ) = (2:ℝ)^60 := by norm_num [s]
    rw [hsR]
    simpa using div_le_div_of_nonneg_right hcR (by positivity : (0 : ℝ) ≤ (2:ℝ)^60)
  have he : ‖radixDFT (2^(d+d)) (root (d+d)) f (row.index+2^d*i) -
      ((evaluateLinear s d xs.toArray).getD i default).value s‖ ≤
      error s (E + ((crossCap : ℝ)/(2:ℝ)^60)*M + 2/(s : ℝ)) (tableError s d) (E+M) d :=
    factorBatchError (s := s) (p := d) (q := d) (i := i) (j := row.index)
      (by decide) (le_refl _) hsmall6 f col tw xs.toArray hi
      (e := E) (g := (crossCap : ℝ)/(2:ℝ)^60) (M := M) (by positivity) hcol
      hcross_err hcap hx
  have heo : (evaluateLinear s d xs.toArray).getD i default =
      asFixed ((decode row.output).getD i (0,0)) := by
    have h := asFixed_run g ht (rowInput g columns row.index)
    rw [(leftRowCheck_sound hr).2.1] at h
    simp only [hscale, hlevels] at h
    have hh := congrArg (fun ys : List Fixed => ys.toArray.getD i default) h.symm
    simp only [fixedArray_getD, List.getD_eq_getElem?_getD] at hh
    cases hopt : (decode row.output)[i]? <;>
      simpa [xs, s, List.getD_eq_getElem?_getD, hopt] using hh
  rw [heo] at he
  let v := asFixed ((decode row.output).getD i (0,0))
  have hd_err : ‖v.value s - (adjustedRealOutput row i).value s‖ ≤ ((2:ℝ)^24)/(2:ℝ)^60 := by
    have hh := (leftRowCheck_sound hr).2.2 i href
    change (v.re - row.reference.getD i 0).natAbs ≤ (2:ℕ)^24 at hh
    have hcast := (Nat.cast_le (α := ℝ)).2 hh
    have ha : |((v.re - row.reference.getD i 0 : ℤ) : ℝ)| ≤ (2:ℝ)^24 := by
      simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hscale' : (s:ℝ) = (2:ℝ)^60 := by simp only [s, Nat.cast_pow, Nat.cast_ofNat]
    have hsh : (0:ℝ) < (s:ℝ) := by rw [hscale']; positivity
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(v.re : ℝ)/(s:ℝ) - ((row.reference.getD i 0 : Int) : ℝ)/(s:ℝ)| +
      |(v.im : ℝ)/(s:ℝ) - (v.im : ℝ)/(s:ℝ)| ≤ _
    rw [sub_self, abs_zero, add_zero, ← sub_div, ← Int.cast_sub,
      abs_div, abs_of_nonneg hsh.le, ← hscale']
    exact div_le_div_of_nonneg_right ha hsh.le
  rw [show d+d = 2*d by omega] at he
  have h := norm_add_le
    (radixDFT (2^(2*d)) (root (2*d)) f (row.index+2^d*i) - v.value s)
    (v.value s - (adjustedRealOutput row i).value s)
  rw [sub_add_sub_cancel] at h
  exact h.trans (add_le_add he hd_err)

theorem enclosedLeftDFT10 (g : Geometry) (columns : List ColumnData) (row : RowData)
    (hscale : g.scale = 2^60) (hlevels : g.levels = 10)
    (ht : ∀ l < g.levels, (g.twiddle l).map asFixed =
      ((twiddles g.scale g.levels).map Array.toList).getD l [])
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (hc : columns.length = 1024)
    (hcols : columns.all (ColumnData.check g) = true)
    (hr : leftRowCheck g columns (2^24) row = true) (hj : row.index < 1024)
    {i : ℕ} (hi : i < 1024) (href : i < row.reference.length) :
    ‖radixDFT 1048576 (root 20) (fun k => (leftFixedInput 1024 columns k).value (2^60))
      (row.index + 1024 * i) - (adjustedRealOutput row i).value (2^60)‖ ≤ transformError10 := by
  have h := enclosedLeftDFT g columns row (d := 10) (crossCap := 12600000)
    (by decide) (by decide) (by decide) (by decide)
    hscale hlevels ht hs (by simpa using hc) hcols hr (by simpa using hj) (by simpa using hi) href
  norm_num [transformError10, secondPassError10, firstPassError10] at h ⊢
  exact h

theorem enclosedLeftDFT11 (g : Geometry) (columns : List ColumnData) (row : RowData)
    (hscale : g.scale = 2^60) (hlevels : g.levels = 11)
    (ht : ∀ l < g.levels, (g.twiddle l).map asFixed =
      ((twiddles g.scale g.levels).map Array.toList).getD l [])
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (hc : columns.length = 2048)
    (hcols : columns.all (ColumnData.check g) = true)
    (hr : leftRowCheck g columns (2^24) row = true) (hj : row.index < 2048)
    {i : ℕ} (hi : i < 2048) (href : i < row.reference.length) :
    ‖radixDFT 4194304 (root 22) (fun k => (leftFixedInput 2048 columns k).value (2^60))
      (row.index + 2048 * i) - (adjustedRealOutput row i).value (2^60)‖ ≤ transformError11 := by
  have h := enclosedLeftDFT g columns row (d := 11) (crossCap := 50300000)
    (by decide) (by decide) (by decide) (by decide)
    hscale hlevels ht hs (by simpa using hc) hcols hr (by simpa using hj) (by simpa using hi) href
  norm_num [transformError11, secondPassError11, firstPassError11] at h ⊢
  exact h

#print axioms transformError10_small
#print axioms transformError11_small
#print axioms enclosedLeftDFT10
#print axioms enclosedLeftDFT11

end MertensFullGrid.LeftCert
