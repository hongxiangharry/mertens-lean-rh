import FastFFT
import CrossFactors
import ListInput

namespace MertensFullGrid.Fast
open MertensAdaptive MertensKernel.Phase

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def asFixed (a : C) : Fixed := ⟨a.1,a.2⟩

@[simp] theorem asFixed_zero : asFixed (0,0) = default := rfl
@[simp] theorem asFixed_add (a b : C) : asFixed (add a b) = (asFixed a).add (asFixed b) := rfl
@[simp] theorem asFixed_sub (a b : C) : asFixed (sub a b) = (asFixed a).sub (asFixed b) := rfl
@[simp] theorem asFixed_mul (s : ℕ) (a b : C) :
    asFixed (mul s a b) = (asFixed a).mul s (asFixed b) := rfl

theorem decode_eq (ws : List Nat) : decode ws = ws.map unpack := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [decode, strict_eq, ih]

private theorem getD_evens (xs : List C) (j : ℕ) :
    (evens xs).getD j (0,0) = xs.getD (2*j) (0,0) := by
  match xs, j with
  | [], _ => simp [evens]
  | [_], 0 => rfl
  | [_], _+1 => simp [evens, Nat.mul_succ]
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: ws, i+1 =>
    rw [show 2*(i+1) = (2*i+1)+1 by omega]
    simpa only [evens, List.getD_cons_succ] using getD_evens ws i

private theorem getD_odds (xs : List C) (j : ℕ) :
    (odds xs).getD j (0,0) = xs.getD (2*j+1) (0,0) := by
  match xs, j with
  | [], _ => simp [odds]
  | [_], _ => simp [odds]
  | _ :: _ :: _, 0 => rfl
  | _ :: _ :: ws, i+1 =>
    rw [show 2*(i+1)+1 = ((2*i+1)+1)+1 by omega]
    simpa only [odds, List.getD_cons_succ] using getD_odds ws i

private theorem asFixed_butterfly (s : ℕ) (ws as bs neg : List C) :
    (butterfly s ws as bs neg).map asFixed =
      List.zipWith Fixed.add (as.map asFixed)
        (List.zipWith (Fixed.mul s) (ws.map asFixed) (bs.map asFixed)) ++
      (neg.map asFixed).reverse ++
      List.zipWith Fixed.sub (as.map asFixed)
        (List.zipWith (Fixed.mul s) (ws.map asFixed) (bs.map asFixed)) := by
  match ws, as, bs with
  | [], _, _ => simp [butterfly]
  | _ :: _, [], _ => simp [butterfly]
  | _ :: _, _ :: _, [] => simp [butterfly]
  | w :: ws, a :: as, b :: bs =>
    rw [butterfly]
    simp only [strict_eq, List.map_cons]
    rw [asFixed_butterfly]
    simp [List.append_assoc]

private theorem asFixed_fft (s d : ℕ) (w : ℕ → List C) (xs : List C) :
    (fft s w d xs).map asFixed =
      fftList s ((List.map asFixed) ∘ w) d (fun i => asFixed (xs.getD i (0,0))) := by
  induction d generalizing xs with
  | zero => cases xs <;> rfl
  | succ d ih =>
    simp only [fft, asFixed_butterfly, ih, List.map_nil, List.reverse_nil, List.append_nil,
      getD_evens, getD_odds, fftList, Function.comp_apply]

private theorem fftList_congr_twiddle (s d : ℕ) {a b : ℕ → List Fixed}
    (h : ∀ l < d, a l = b l) (f : ℕ → Fixed) :
    fftList s a d f = fftList s b d f := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    have h' : ∀ l < d, a l = b l := fun l hl => h l (by omega)
    simp only [fftList, ih h', h d (by omega)]

theorem asFixed_run (g : Geometry)
    (ht : ∀ l < g.levels, (g.twiddle l).map asFixed =
      ((twiddles g.scale g.levels).map Array.toList).getD l [])
    (xs : List C) :
    (g.run xs).map asFixed =
      (evaluateLinear g.scale g.levels (xs.map asFixed).toArray).toList := by
  unfold Geometry.run evaluateLinear
  rw [asFixed_fft]
  have h : ∀ l < g.levels, ((List.map asFixed) ∘ g.twiddle) l =
      ((twiddles g.scale g.levels).map Array.toList).getD l [] := ht
  rw [fftList_congr_twiddle g.scale g.levels h]
  congr
  funext i
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases xs[i]? <;> rfl

private theorem asFixed_step (s n : ℕ) (seed z : C) :
    asFixed (step s seed n z) =
      (List.replicate n ()).foldl (fun a _ => (asFixed seed).mul s a) (asFixed z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    simp only [step, strict_eq, ih, asFixed_mul, List.replicate_succ, List.foldl_cons]

private theorem foldl_iter (s n : ℕ) (seed : Fixed) :
    (List.replicate n ()).foldl (fun a _ => seed.mul s a) (fixedOne s) =
      fixedTwiddleIter s seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    rfl

private theorem asFixed_powers (s n : ℕ) (seed z : C) :
    (powers s seed (n+1) z).map asFixed =
      (List.replicate n ()).scanl (fun a _ => (asFixed seed).mul s a) (asFixed z) := by
  induction n generalizing z with
  | zero => simp [powers, strict_eq]
  | succ n ih =>
    rw [powers]
    simp only [strict_eq, List.map_cons, ih, asFixed_mul, List.replicate_succ, List.scanl_cons]

theorem asFixed_cross (g : Geometry)
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (j : ℕ) :
    (g.cross j).map asFixed = crossRowAt g.scale g.levels j := by
  have hn : g.width = (g.width-1)+1 := by
    have h : 0 < g.width := by unfold Geometry.width; positivity
    omega
  change (powers g.scale (step g.scale (unpack g.crossSeed) j ((g.scale : Int),0))
    g.width ((g.scale : Int),0)).map asFixed = crossRowAt g.scale g.levels j
  rw [hn, asFixed_powers, asFixed_step,
    hs, show asFixed ((g.scale:Int),0) = fixedOne g.scale from rfl, foldl_iter]
  rfl

theorem asFixed_multiply (s : ℕ) (ws xs : List C) :
    (multiply s ws xs).map asFixed =
      List.zipWith (Fixed.mul s) (ws.map asFixed) (xs.map asFixed) := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih => cases xs <;> simp [multiply, strict_eq, ih]

/-- The input index is `x + 512*y`, with one column record per `x`. -/
def fixedInput (columns : List ColumnData) (k : ℕ) : Fixed :=
  asFixed ((decode (columns.getD (k % 512) default).input).getD (k / 512) (0,0))

/-- Keep the two-pass real part and set the imaginary part to the verified
Horner numerator. This adjusts each sample by at most the replay cap. -/
def adjustedOutput (row : RowData) (i : ℕ) : Fixed :=
  ⟨((decode row.output).getD i (0,0)).1, row.reference.getD i 0⟩

theorem fixedInput_slice (columns : List ColumnData) {x y : ℕ} (hx : x < 512) :
    fixedInput columns (x+512*y) =
      asFixed ((decode (columns.getD x default).input).getD y (0,0)) := by
  unfold fixedInput
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left x y (by decide), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem fixedArray_getD (zs : List C) (i : ℕ) :
    (zs.map asFixed).toArray.getD i default = asFixed (zs.getD i (0,0)) := by
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD,
    List.getElem?_map]
  cases zs[i]? <;> rfl

private theorem decode_eq_at {ws : List ℕ} {j : ℕ} (hj : j < ws.length) :
    (decode ws).getD j (0,0) = unpack (ws.getD j 0) := by
  rw [decode_eq]
  have hj' : j < (ws.map unpack).length := by simpa using hj
  rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hj, List.getElem_map]

private theorem column_word_norm (w : ℕ) :
    ‖(asFixed (unpack w)).value (2^60)‖ ≤ (32 : ℝ) := by
  have bound (m : ℕ) (hm : m < 2^65) : |(m : ℝ) - 2^64| ≤ 2^64 := by
    have hmr : (m : ℝ) < 2^65 := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).2 hm
    have hm0 : (0 : ℝ) ≤ m := by positivity
    rw [abs_le]
    constructor <;> linarith
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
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
  · rw [decode_eq_at hj]
    exact column_word_norm _
  · have hn : ws[j]? = none := by simp [hj]
    rw [decode_eq, List.getD_eq_getElem?_getD, List.getElem?_map, hn]
    have hz : (asFixed ((Option.map unpack none).getD (0,0))).value (2^60) = 0 := by
      apply Complex.ext <;> simp [asFixed, Fixed.value]
    rw [hz, norm_zero]
    norm_num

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
  have he := fixedArray_getD (decode c.output.toList) j
  rw [decode_eq_at hl] at he
  simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
    List.getD_eq_getElem?_getD, Array.getElem?_toList] at hd he ⊢
  exact hd.symm.trans he

noncomputable def firstPassError : ℝ :=
  error (2^60) 0 (tableError (2^60) 9) 32 9

private noncomputable def secondPassError : ℝ :=
  let E := firstPassError
  let M := 512*32 + E
  error (2^60) (E + (3147000/(2:ℝ)^60)*M + 2/((2^60 : ℕ) : ℝ))
    (tableError (2^60) 9) (E+M) 9

noncomputable def transformError : ℝ :=
  secondPassError + ((2:ℝ)^24)/(2:ℝ)^60

theorem transformError_small : transformError ≤ 1/1000 := by
  norm_num [transformError, secondPassError, firstPassError, error, tableError]

attribute [local irreducible] radixDFT

set_option maxHeartbeats 6000000 in
/-- Exact integer certificates for the two passes enclose the complex
transform of the fixed bucket inputs. The adjusted output reads the same
imaginary numerator as the corresponding Horner lane. -/
theorem enclosedFixedDFT (g : Geometry) (columns : List ColumnData) (row : RowData)
    (hscale : g.scale = 2^60) (hlevels : g.levels = 9)
    (ht : ∀ l < g.levels, (g.twiddle l).map asFixed =
      ((twiddles g.scale g.levels).map Array.toList).getD l [])
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (hc : columns.length = 512)
    (hcols : columns.all (ColumnData.check g) = true)
    (hr : row.check g columns (2^24) = true) (hj : row.index < 512)
    {i : ℕ} (hi : i < 512) (href : i < row.reference.length) :
    ‖radixDFT 262144 (root 18) (fun k => (fixedInput columns k).value (2^60))
      (row.index + 512*i) - (adjustedOutput row i).value (2^60)‖ ≤ transformError := by
  let s := (2^60 : ℕ)
  let col (x : ℕ) := asFixed (unpack ((columns.getD x default).output.getD row.index 0))
  let xs := (rowInput g columns row.index).map asFixed
  let tw (x : ℕ) := (crossRowAt s 9 row.index).getD x default
  let f k := (fixedInput columns k).value s
  let E := firstPassError
  let C := (512*32 : ℝ) + E
  have h32 (k : ℕ) : ‖f k‖ ≤ 32 := decode_norm _ _
  have hc0 (x : ℕ) (hx : x < 512) : (columns.getD x default).check g = true := by
    have hx' : x < columns.length := by simpa [hc] using hx
    rw [List.getD_eq_getElem _ _ hx']
    exact List.all_eq_true.mp hcols _ (List.getElem_mem hx')
  have hgW : g.width = 512 := by norm_num [Geometry.width, hlevels]
  have hcol (x : ℕ) (hx : x < 512) :
      ‖radixDFT 512 (root 9) (fun y => f (x+512*y)) row.index - (col x).value s‖ ≤ E := by
    let a := ((decode (columns.getD x default).input).map asFixed).toArray
    have hy (y : ℕ) : f (x+512*y) = (a.getD y default).value s := by
      dsimp [f, a]
      rw [fixedInput_slice columns hx, fixedArray_getD]
    have he : (evaluate s 9 a).getD row.index default = col x := by
      have hp := columnOutputAt (columns.getD x default) g ht (hc0 x hx) (by simpa [hgW] using hj)
      simpa [hscale, hlevels, s, a, col] using hp
    have hk := evaluate_error (s := s) (d := 9) (by decide) (by decide) (by decide)
      a (fun y => f (x+512*y)) (ei := 0) (M := 32) (fun y _ => by rw [hy]; simp)
      (fun y _ => h32 _) hj
    rw [he] at hk
    exact hk
  have hcap (x : ℕ) (hx : x < 512) : ‖(col x).value s‖ ≤ C := by
    let z := radixDFT 512 (root 9) (fun y => f (x+512*y)) row.index
    have ha : ‖z‖ ≤ (512*32 : ℝ) := dft_norm_uniform (fun k _ => h32 _)
    have hb : ‖(col x).value s-z‖ ≤ E := by simpa [norm_sub_rev] using hcol x hx
    have ht0 := norm_add_le z ((col x).value s-z)
    have he : z + ((col x).value s-z) = (col x).value s := by abel
    rw [he] at ht0
    exact ht0.trans (add_le_add ha hb)
  have hx (x : ℕ) (hx : x < 512) :
      xs.toArray.getD x default = (tw x).mul s (col x) := by
    have hh := rowInput_at g columns (j := row.index) hs
      (by simpa [hgW] using hx) (by simpa [hc] using hx)
    simpa [xs, tw, col, hscale, hlevels, s] using hh
  have he : ‖radixDFT 262144 (root 18) f (row.index+512*i) -
      ((evaluateLinear s 9 xs.toArray).getD i default).value s‖ ≤ secondPassError :=
    factorBatchError (s := s) (p := 9) (q := 9) (i := i) (j := row.index)
    (by decide) (by decide) (by decide) f col tw xs.toArray hi
    (e := E) (g := 3147000/(2:ℝ)^60) (M := C) (by positivity) hcol
    (fun x hx => by
      simpa [tw, crossRow, s, Nat.cast_pow, Nat.cast_ofNat, show (2:ℝ)^60 = 1152921504606846976 by norm_num] using
        crossRow_error (s := s) (by decide) (by decide) (by decide) hx hj)
    hcap hx
  have heo : (evaluateLinear s 9 xs.toArray).getD i default =
      asFixed ((decode row.output).getD i (0,0)) := by
    have h := asFixed_run g ht (rowInput g columns row.index)
    rw [(RowData.sound hr).2.1] at h
    simp only [hscale, hlevels] at h
    have hh := congrArg (fun ys : List Fixed => ys.toArray.getD i default) h.symm
    simp only [fixedArray_getD, List.getD_eq_getElem?_getD] at hh
    cases hopt : (decode row.output)[i]? <;>
      simpa [xs, s, List.getD_eq_getElem?_getD, hopt] using hh
  rw [heo] at he
  let v := asFixed ((decode row.output).getD i (0,0))
  have hd : ‖v.value s - (adjustedOutput row i).value s‖ ≤ ((2:ℝ)^24)/(2:ℝ)^60 := by
    have hh := (RowData.sound hr).2.2 i href
    change (v.im - row.reference.getD i 0).natAbs ≤ (2:ℕ)^24 at hh
    have hcast := (Nat.cast_le (α := ℝ)).2 hh
    have ha : |((v.im - row.reference.getD i 0 : ℤ) : ℝ)| ≤ (2:ℝ)^24 := by
      simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_pow, Nat.cast_ofNat] using hcast
    have hscale' : (s:ℝ) = (2:ℝ)^60 := by simp only [s, Nat.cast_pow, Nat.cast_ofNat]
    have hsh : (0:ℝ) < (s:ℝ) := by rw [hscale']; positivity
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |(v.re : ℝ)/(s:ℝ) - (v.re : ℝ)/(s:ℝ)| +
      |(v.im : ℝ)/(s:ℝ) - ((row.reference.getD i 0 : Int) : ℝ)/(s:ℝ)| ≤ _
    rw [sub_self, abs_zero, zero_add, ← sub_div, ← Int.cast_sub,
      abs_div, abs_of_nonneg hsh.le, ← hscale']
    exact div_le_div_of_nonneg_right ha hsh.le
  have h := norm_add_le
    (radixDFT 262144 (root 18) f (row.index+512*i) - v.value s)
    (v.value s-(adjustedOutput row i).value s)
  rw [sub_add_sub_cancel] at h
  change ‖radixDFT 262144 (root 18) f (row.index+512*i) -
    (adjustedOutput row i).value s‖ ≤ secondPassError + ((2:ℝ)^24)/(2:ℝ)^60
  exact h.trans (add_le_add he hd)

#print axioms asFixed_run
#print axioms asFixed_cross
#print axioms asFixed_multiply
#print axioms transformError_small
#print axioms enclosedFixedDFT

end MertensFullGrid.Fast
