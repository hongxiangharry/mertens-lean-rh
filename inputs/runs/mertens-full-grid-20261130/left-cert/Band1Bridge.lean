module
public import LeftMCBounds
public import TiltedInterpolation
import LeftCertHelpers
import B1BucketTotal
import B1M0InputTotal
import B1M1InputTotal
import B1M2InputTotal
import B1M3InputTotal
import B1M4InputTotal
import B1M5InputTotal
import B1M6InputTotal
import B1M0Rows
import B1M1Rows
import B1M2Rows
import B1M3Rows
import B1M4Rows
import B1M5Rows
import B1M6Rows

namespace MertensFullGrid.LeftCert.Band1Bridge

open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel MertensFullGrid.Fast
open MertensFullGrid.LeftCoeff MertensFullGrid.LeftCert
open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

private theorem column_word_norm' (w : ℕ) :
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

private theorem asFixed_column_at' (columns : List ColumnData) {x j : ℕ}
    (hx : x < columns.length) :
    ((rowRaw columns j).map asFixed).getD x default =
      asFixed (unpack ((columns.getD x default).output.getD j 0)) := by
  unfold rowRaw
  simp only [decode_eq, List.map_map]
  have hl : x < (columns.map (asFixed ∘ unpack ∘ (fun c : ColumnData => c.output.getD j 0))).length :=
    by simpa using hx
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hx, List.getElem_map]
  rfl

private theorem rowInput_at' (g : Geometry) (columns : List ColumnData) {x j : ℕ}
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (hx : x < g.width) (hc : x < columns.length) :
    ((rowInput g columns j).map asFixed).toArray.getD x default =
      ((crossRowAt g.scale g.levels j).getD x default).mul g.scale
        (asFixed (unpack ((columns.getD x default).output.getD j 0))) := by
  unfold rowInput
  rw [asFixed_multiply, asFixed_cross g hs]
  have hw : x < (crossRowAt g.scale g.levels j).length := by rw [crossRowAt_length]; exact hx
  have hr : x < ((rowRaw columns j).map asFixed).length := by simpa [rowRaw, decode_eq] using hc
  have hz : x < (List.zipWith (Fixed.mul g.scale)
      (crossRowAt g.scale g.levels j) ((rowRaw columns j).map asFixed)).length := by
    simpa [List.length_zipWith, lt_min_iff] using And.intro hw hr
  rw [← asFixed_column_at' columns hc, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  have hz' : (List.zipWith (Fixed.mul g.scale)
     (crossRowAt g.scale g.levels j) ((rowRaw columns j).map asFixed))[x]? =
      some ((List.zipWith (Fixed.mul g.scale)
       (crossRowAt g.scale g.levels j) ((rowRaw columns j).map asFixed))[x]'hz) := List.getElem?_eq_getElem hz
  rw [hz', Option.getD_some, List.getElem_zipWith,
    List.getD_eq_getElem _ _ hw, List.getD_eq_getElem _ _ hr]

private theorem fixedArray_getD' (xs : List Fixed) (j : ℕ) :
    xs.toArray.getD j default = xs.getD j default := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

private theorem dft_norm_uniform' {n d j : ℕ} {f : ℕ → ℂ} {M : ℝ}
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

private theorem leftFixedInput_slice' (columns : List ColumnData) {w x y : ℕ}
    (hx : x < w) :
    leftFixedInput w columns (x + w * y) =
      asFixed (unpack ((columns.getD x default).input.getD y zeroWord)) := by
  unfold leftFixedInput
  have hpos : 0 < w := lt_of_le_of_lt (Nat.zero_le x) hx
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left x y hpos, Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem columnOutputAt' (c : ColumnData) (g : Geometry)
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

private theorem enclosedLeftDFT10_raw (g : Geometry) (columns : List ColumnData) (row : RowData)
    (hscale : g.scale = 2^60) (hlevels : g.levels = 10)
    (ht : ∀ l < g.levels, (g.twiddle l).map asFixed =
      ((twiddles g.scale g.levels).map Array.toList).getD l [])
    (hs : asFixed (unpack g.crossSeed) = fixedTwiddleSeed g.scale (2*g.levels-1))
    (hc : columns.length = 1024)
    (hcols : columns.all (ColumnData.check g) = true)
    (hr : leftRowCheck g columns (2^24) row = true) (hj : row.index < 1024)
    {i : ℕ} (hi : i < 1024) :
    ‖radixDFT 1048576 (root 20) (fun k => (leftFixedInput 1024 columns k).value (2^60))
      (row.index + 1024 * i) - (asFixed ((decode row.output).getD i (0, 0))).value (2^60)‖ ≤ 1 / 1000 := by
  let s := (2^60 : ℕ)
  let col (x : ℕ) := asFixed (unpack ((columns.getD x default).output.getD row.index 0))
  let xs := (rowInput g columns row.index).map asFixed
  let tw (x : ℕ) := (crossRowAt s 10 row.index).getD x default
  let f k := (leftFixedInput 1024 columns k).value s
  let E := error s 0 (tableError s 10) 32 10
  let M := (1024 : ℝ) * 32 + E
  have h32 (k : ℕ) : ‖f k‖ ≤ 32 := by
    unfold f leftFixedInput
    by_cases hy : k / 1024 < (columns.getD (k % 1024) default).input.length
    · rw [List.getD_eq_getElem _ _ hy]; exact column_word_norm' _
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hy), Option.getD_none]
      exact column_word_norm' zeroWord
  have hc0 (x : ℕ) (hx : x < 1024) : (columns.getD x default).check g = true := by
    have hx' : x < columns.length := by simpa [hc] using hx
    rw [List.getD_eq_getElem _ _ hx']
    exact List.all_eq_true.mp hcols _ (List.getElem_mem hx')
  have hgW : g.width = 1024 := by simp [Geometry.width, hlevels]
  have hcol (x : ℕ) (hx : x < 1024) :
      ‖radixDFT 1024 (root 10) (fun y => f (x + 1024 * y)) row.index - (col x).value s‖ ≤ E := by
    let a := ((decode (columns.getD x default).input).map asFixed).toArray
    have hy (y : ℕ) : f (x + 1024 * y) = (a.getD y default).value s := by
      dsimp [f, a]
      rw [leftFixedInput_slice' columns hx, fixedArray_getD']
      simp only [decode_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases hopt : (columns[x]?.getD default).input[y]? with
      | none => apply Complex.ext <;> norm_num [asFixed, unpack, zeroWord, Fixed.value, show (default : Fixed) = ⟨0, 0⟩ from rfl]
      | some w => rfl
    have he : (evaluate s 10 a).getD row.index default = col x := by
      have hp := columnOutputAt' (columns.getD x default) g ht (hc0 x hx) (by simpa [hgW] using hj)
      simpa [hscale, hlevels, s, a, col] using hp
    have hk := evaluate_error (s := s) (d := 10) (by decide) (by decide) (by decide)
      a (fun y => f (x + 1024 * y)) (ei := 0) (M := 32) (fun y _ => by rw [hy]; simp)
      (fun y _ => h32 _) (by simpa using hj)
    rw [he] at hk
    simpa using hk
  have hcap (x : ℕ) (hx : x < 1024) : ‖(col x).value s‖ ≤ M := by
    let z := radixDFT 1024 (root 10) (fun y => f (x + 1024 * y)) row.index
    have ha : ‖z‖ ≤ (1024 : ℝ) * 32 := by simpa using dft_norm_uniform' (n := 1024) (d := 10) (j := row.index) (fun k _ => h32 _)
    have hb : ‖(col x).value s - z‖ ≤ E := by simpa [norm_sub_rev] using hcol x hx
    have ht0 := norm_add_le z ((col x).value s - z)
    have he : z + ((col x).value s - z) = (col x).value s := by abel
    rw [he] at ht0
    simpa [M] using ht0.trans (add_le_add ha hb)
  have hx (x : ℕ) (hx : x < 1024) :
      xs.toArray.getD x default = (tw x).mul s (col x) := by
    have hh := rowInput_at' g columns (j := row.index) hs (by simpa [hgW] using hx) (by simpa [hc] using hx)
    simpa [xs, tw, col, hscale, hlevels, s] using hh
  have hcross_err : ∀ x < 1024, ‖root 20 ^ (x * row.index) - (tw x).value s‖ ≤ (12600000 : ℝ) / (2 : ℝ) ^ 60 := by
    intro x hx
    have hcr := crossRowAt_error (s := s) (d := 10) (by decide) (le_refl _) (by decide)
      (by decide : (2^10 - 1) * (12 * (2^10 - 1) + 2) ≤ 2^60) (by simpa using hx) (by simpa using hj)
    refine hcr.trans ?_
    norm_num [s]
  have he : ‖radixDFT 1048576 (root 20) f (row.index + 1024 * i) -
      ((evaluateLinear s 10 xs.toArray).getD i default).value s‖ ≤ secondPassError10 := by
    have h := factorBatchError (s := s) (p := 10) (q := 10) (i := i) (j := row.index)
      (by decide) (le_refl _) (by decide) f col tw xs.toArray (by simpa using hi)
      (e := E) (g := (12600000 : ℝ) / (2 : ℝ) ^ 60) (M := M) (by positivity)
      (fun x hx' => by simpa using hcol x hx')
      (fun x hx' => by simpa using hcross_err x hx')
      (fun x hx' => by simpa using hcap x hx')
      (fun x hx' => by simpa using hx x hx')
    simpa [secondPassError10, firstPassError10, E, M, s] using h
  have heo : (evaluateLinear s 10 xs.toArray).getD i default =
      asFixed ((decode row.output).getD i (0, 0)) := by
    have h := asFixed_run g ht (rowInput g columns row.index)
    rw [(leftRowCheck_sound hr).2.1] at h
    simp only [hscale, hlevels] at h
    have hh := congrArg (fun ys : List Fixed => ys.toArray.getD i default) h.symm
    simp only [fixedArray_getD', List.getD_eq_getElem?_getD] at hh
    cases hopt : (decode row.output)[i]? <;>
      simpa [xs, s, List.getD_eq_getElem?_getD, hopt] using hh
  rw [heo] at he
  refine he.trans ?_
  have h1 : secondPassError10 ≤ transformError10 := by
    unfold transformError10; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ 24 / (2 : ℝ) ^ 60 by positivity]
  exact h1.trans transformError10_small

private noncomputable def fftInput (p k : ℕ) : ℂ :=
  match p with
  | 0 => (leftFixedInput 1024 B1M0Columns.columns k).value (2 ^ 60)
  | 1 => (leftFixedInput 1024 B1M1Columns.columns k).value (2 ^ 60)
  | 2 => (leftFixedInput 1024 B1M2Columns.columns k).value (2 ^ 60)
  | 3 => (leftFixedInput 1024 B1M3Columns.columns k).value (2 ^ 60)
  | 4 => (leftFixedInput 1024 B1M4Columns.columns k).value (2 ^ 60)
  | 5 => (leftFixedInput 1024 B1M5Columns.columns k).value (2 ^ 60)
  | 6 => (leftFixedInput 1024 B1M6Columns.columns k).value (2 ^ 60)
  | _ => 0

private def rowAt (p r : ℕ) : RowData :=
  match p with
  | 0 => B1M0Rows.rows.getD r default
  | 1 => B1M1Rows.rows.getD r default
  | 2 => B1M2Rows.rows.getD r default
  | 3 => B1M3Rows.rows.getD r default
  | 4 => B1M4Rows.rows.getD r default
  | 5 => B1M5Rows.rows.getD r default
  | 6 => B1M6Rows.rows.getD r default
  | _ => default

private noncomputable def center (j p : ℕ) : ℂ :=
  (asFixed ((decode (rowAt p (j % 1024)).output).getD (j / 1024) (0, 0))).value (2 ^ 60)

private def ref (j p : ℕ) : ℤ :=
  (asFixed ((decode (rowAt p (j % 1024)).output).getD (j / 1024) (0, 0))).re

private theorem center_re (p j : ℕ) : (center j p).re = (ref j p : ℝ) / (2 ^ 60 : ℕ) := by
  simp [center, ref, Fixed.value]

private theorem rowAt_index (p : ℕ) (hp : p < 7) (r : ℕ) (hr : r < 1024) : (rowAt p r).index = r := by
  have hidx : ∀ (rs : List RowData), rs.map RowData.index = List.range 1024 → (rs.getD r default).index = r := by
    intro rs h
    have hlen : rs.length = 1024 := by have := congrArg List.length h; simpa using this
    rw [List.getD_eq_getElem _ _ (by omega)]
    have h1 := congrArg (fun xs : List ℕ => xs[r]?) h
    simp [List.getElem?_map, List.getElem?_eq_getElem (by omega : r < rs.length), List.getElem?_range hr] at h1
    exact h1
  match p, hp with
  | 0, _ => exact hidx B1M0Rows.rows B1M0Rows.rows_index
  | 1, _ => exact hidx B1M1Rows.rows B1M1Rows.rows_index
  | 2, _ => exact hidx B1M2Rows.rows B1M2Rows.rows_index
  | 3, _ => exact hidx B1M3Rows.rows B1M3Rows.rows_index
  | 4, _ => exact hidx B1M4Rows.rows B1M4Rows.rows_index
  | 5, _ => exact hidx B1M5Rows.rows B1M5Rows.rows_index
  | 6, _ => exact hidx B1M6Rows.rows B1M6Rows.rows_index

private theorem fft_err (p : ℕ) (hp : p < 7) (j : ℕ) (hj : j < 1048576) :
    ‖radixDFT (2 ^ 20) (root 20) (fftInput p) j - center j p‖ ≤ 1 / 1000 := by
  have hr : j % 1024 < 1024 := Nat.mod_lt j (by decide)
  have hi : j / 1024 < 1024 := by rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 1024)]; omega
  have hidx := rowAt_index p hp (j % 1024) hr
  have hj_eq : (rowAt p (j % 1024)).index + 1024 * (j / 1024) = j := by
    rw [hidx]; have := Nat.div_add_mod j 1024; omega
  match p, hp with
  | 0, _ =>
    have hrc : leftRowCheck leftGeom10 B1M0Columns.columns (2 ^ 24) (rowAt 0 (j % 1024)) = true := by
      have hlen : B1M0Rows.rows.length = 1024 := B1M0Rows.rows_length
      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % 1024 < B1M0Rows.rows.length)] using
        List.all_eq_true.mp B1M0Rows.rows_checked _ (List.getElem_mem (by omega : j % 1024 < B1M0Rows.rows.length))
    have henc := enclosedLeftDFT10_raw leftGeom10 B1M0Columns.columns (rowAt 0 (j % 1024))
      rfl rfl leftGeom10_twiddle leftGeom10_crossSeed B1M0Columns.columns_length B1M0Columns.columns_checked hrc (by omega) hi
    rw [hj_eq] at henc; exact henc
  | 1, _ =>
    have hrc : leftRowCheck leftGeom10 B1M1Columns.columns (2 ^ 24) (rowAt 1 (j % 1024)) = true := by
      have hlen : B1M1Rows.rows.length = 1024 := B1M1Rows.rows_length
      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % 1024 < B1M1Rows.rows.length)] using
        List.all_eq_true.mp B1M1Rows.rows_checked _ (List.getElem_mem (by omega : j % 1024 < B1M1Rows.rows.length))
    have henc := enclosedLeftDFT10_raw leftGeom10 B1M1Columns.columns (rowAt 1 (j % 1024))
      rfl rfl leftGeom10_twiddle leftGeom10_crossSeed B1M1Columns.columns_length B1M1Columns.columns_checked hrc (by omega) hi
    rw [hj_eq] at henc; exact henc
  | 2, _ =>
    have hrc : leftRowCheck leftGeom10 B1M2Columns.columns (2 ^ 24) (rowAt 2 (j % 1024)) = true := by
      have hlen : B1M2Rows.rows.length = 1024 := B1M2Rows.rows_length
      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % 1024 < B1M2Rows.rows.length)] using
        List.all_eq_true.mp B1M2Rows.rows_checked _ (List.getElem_mem (by omega : j % 1024 < B1M2Rows.rows.length))
    have henc := enclosedLeftDFT10_raw leftGeom10 B1M2Columns.columns (rowAt 2 (j % 1024))
      rfl rfl leftGeom10_twiddle leftGeom10_crossSeed B1M2Columns.columns_length B1M2Columns.columns_checked hrc (by omega) hi
    rw [hj_eq] at henc; exact henc
  | 3, _ =>
    have hrc : leftRowCheck leftGeom10 B1M3Columns.columns (2 ^ 24) (rowAt 3 (j % 1024)) = true := by
      have hlen : B1M3Rows.rows.length = 1024 := B1M3Rows.rows_length
      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % 1024 < B1M3Rows.rows.length)] using
        List.all_eq_true.mp B1M3Rows.rows_checked _ (List.getElem_mem (by omega : j % 1024 < B1M3Rows.rows.length))
    have henc := enclosedLeftDFT10_raw leftGeom10 B1M3Columns.columns (rowAt 3 (j % 1024))
      rfl rfl leftGeom10_twiddle leftGeom10_crossSeed B1M3Columns.columns_length B1M3Columns.columns_checked hrc (by omega) hi
    rw [hj_eq] at henc; exact henc
  | 4, _ =>
    have hrc : leftRowCheck leftGeom10 B1M4Columns.columns (2 ^ 24) (rowAt 4 (j % 1024)) = true := by
      have hlen : B1M4Rows.rows.length = 1024 := B1M4Rows.rows_length
      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % 1024 < B1M4Rows.rows.length)] using
        List.all_eq_true.mp B1M4Rows.rows_checked _ (List.getElem_mem (by omega : j % 1024 < B1M4Rows.rows.length))
    have henc := enclosedLeftDFT10_raw leftGeom10 B1M4Columns.columns (rowAt 4 (j % 1024))
      rfl rfl leftGeom10_twiddle leftGeom10_crossSeed B1M4Columns.columns_length B1M4Columns.columns_checked hrc (by omega) hi
    rw [hj_eq] at henc; exact henc
  | 5, _ =>
    have hrc : leftRowCheck leftGeom10 B1M5Columns.columns (2 ^ 24) (rowAt 5 (j % 1024)) = true := by
      have hlen : B1M5Rows.rows.length = 1024 := B1M5Rows.rows_length
      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % 1024 < B1M5Rows.rows.length)] using
        List.all_eq_true.mp B1M5Rows.rows_checked _ (List.getElem_mem (by omega : j % 1024 < B1M5Rows.rows.length))
    have henc := enclosedLeftDFT10_raw leftGeom10 B1M5Columns.columns (rowAt 5 (j % 1024))
      rfl rfl leftGeom10_twiddle leftGeom10_crossSeed B1M5Columns.columns_length B1M5Columns.columns_checked hrc (by omega) hi
    rw [hj_eq] at henc; exact henc
  | 6, _ =>
    have hrc : leftRowCheck leftGeom10 B1M6Columns.columns (2 ^ 24) (rowAt 6 (j % 1024)) = true := by
      have hlen : B1M6Rows.rows.length = 1024 := B1M6Rows.rows_length
      simpa only [rowAt, List.getD_eq_getElem _ _ (by omega : j % 1024 < B1M6Rows.rows.length)] using
        List.all_eq_true.mp B1M6Rows.rows_checked _ (List.getElem_mem (by omega : j % 1024 < B1M6Rows.rows.length))
    have henc := enclosedLeftDFT10_raw leftGeom10 B1M6Columns.columns (rowAt 6 (j % 1024))
      rfl rfl leftGeom10_twiddle leftGeom10_crossSeed B1M6Columns.columns_length B1M6Columns.columns_checked hrc (by omega) hi
    rw [hj_eq] at henc; exact henc

private theorem bridge_horner_all :
    (List.range' 1046922 61).all (fun j =>
      decide (hornerInt (2 ^ 20) ((j : ℤ) - (523461 : ℤ)) 7 (ref j) ≤ 0)) = true := by
  decide +kernel

public theorem band1_bridge_signedWave_upper {u : ℝ}
    (hlo : (32655542729125067743 : ℝ) / (scale : ℝ) + ((1046922 : ℝ) - (523461 : ℝ)) / (2 ^ 20 : ℕ) ≤ u)
    (hhi : u ≤ (33806646723783898454 : ℝ) / (scale : ℝ) + ((0 : ℝ) - (523405 : ℝ)) / (2 ^ 20 : ℕ)) :
    signedWave leftAmp leftGamma u ≤ 0.40 := by
  have hcert := bucket_dft_error_of_certs (32655542729125067743) (575551456187252736) 20 523461
    (by norm_num [scale]) (by norm_num [scale]) (by decide)
    B1BucketTotal.allBins B1BucketTotal.bins_idx B1BucketTotal.bins_chk B1BucketTotal.amp_eq fftInput
    (fun p hp k hk => by
      match p, hp with
      | 0, _ => exact B1M0InputTotal.input_eq k hk
      | 1, _ => exact B1M1InputTotal.input_eq k hk
      | 2, _ => exact B1M2InputTotal.input_eq k hk
      | 3, _ => exact B1M3InputTotal.input_eq k hk
      | 4, _ => exact B1M4InputTotal.input_eq k hk
      | 5, _ => exact B1M5InputTotal.input_eq k hk
      | 6, _ => exact B1M6InputTotal.input_eq k hk)
  dsimp only at hcert
  obtain ⟨hres0, hbucket0⟩ := hcert
  have hhorner : ∀ j : ℕ, 1046922 ≤ j → j < 1046983 →
      hornerInt (2 ^ 20) ((j : ℤ) - (523461 : ℤ)) 7 (ref j) ≤ 0 := by
    intro j hjlo hjhi
    have hmem : j ∈ List.range' 1046922 61 := List.mem_range'.mpr ⟨j - 1046922, by omega, by omega⟩
    have h := List.all_eq_true.mp bridge_horner_all j hmem
    simpa only [decide_eq_true_eq] using h
  have hmain := band_signedWave_upper leftAmp leftGamma _ 20 523461 1046922 1046983 (by omega)
    ((32655542729125067743 : ℝ) / (scale : ℝ)) 0 fftInput center ref
    (vMax := 0.501) (R := 1.575) (massCap := 22.3) (curvCap := 1.75e12) (bucketErr := 25 / 10000) (fftErr := 1 / 1000) (u := u)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun j hjlo hjhi => by
      have h1 : (j : ℝ) ≥ (1046922 : ℝ) := by exact_mod_cast hjlo
      have h2 : (j : ℝ) ≤ (1046982 : ℝ) := by exact_mod_cast (show j ≤ 1046982 by omega)
      rw [abs_le]; constructor <;> norm_num <;> linarith)
    (fun i => (mul_le_mul_of_nonneg_right (hres0 i) (by norm_num : (0 : ℝ) ≤ 0.501)).trans (by norm_num))
    total_leftAmp_mass_le total_leftAmp_curv_le
    (fun p hp j _ _ => hbucket0 p hp j)
    (fun p hp j _ hjhi => fft_err p hp j (by omega))
    (fun p _ j _ _ => center_re p j)
    hhorner
    (by norm_num [scale]; linarith only [hlo])
    (by norm_num [scale]; linarith only [hhi])
  refine hmain.trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]

#print axioms band1_bridge_signedWave_upper

end MertensFullGrid.LeftCert.Band1Bridge
