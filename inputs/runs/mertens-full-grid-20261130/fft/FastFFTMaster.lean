import FFTMatrixData
import FastGeometryProof
import HornerGrid

namespace MertensFullGrid.Fast
open MertensAdaptive MertensKernel.Phase

def input (p j : ℕ) : Fixed := fixedInput (FFTMatrix.columns p) j

def rowAt (p r : ℕ) : RowData := (FFTMatrix.rows p).getD r default

def output (p j : ℕ) : Fixed := adjustedOutput (rowAt p (j%512)) (j/512)

private theorem row_at_index {p r : ℕ} (hp : p < 7) (hr : r < 512) :
    (rowAt p r).index = r := by
  have hs : r < (FFTMatrix.rows p).length := by rw [FFTMatrix.rows_size hp]; exact hr
  have ht : r < ((FFTMatrix.rows p).map RowData.index).length := by simpa using hs
  have hg : r < (List.range 512).length := by simpa using hr
  have h := congrArg (fun xs : List ℕ => xs.getD r 0) (FFTMatrix.rows_ordered hp)
  rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ hg, List.getElem_map,
    List.getElem_range] at h
  unfold rowAt
  rw [List.getD_eq_getElem _ _ hs]
  exact h

private theorem row_at_mem {p r : ℕ} (hp : p < 7) (hr : r < 512) :
    rowAt p r ∈ FFTMatrix.rows p := by
  have hs : r < (FFTMatrix.rows p).length := by rw [FFTMatrix.rows_size hp]; exact hr
  unfold rowAt
  rw [List.getD_eq_getElem _ _ hs]
  exact List.getElem_mem hs

theorem row_at_reference {p r : ℕ} (hp : p < 7) (hr : r < 512) :
    (rowAt p r).reference = (laneWords r).map (fun w => signedField w p) := by
  have hs : r < (FFTMatrix.rows p).length := by rw [FFTMatrix.rows_size hp]; exact hr
  have hx : r < ((FFTMatrix.rows p).map RowData.reference).length := by simpa using hs
  have hl : r < packets.length := by rw [packetCount]; exact hr
  have ht : r < (packets.map (fun pk => pk.2.words.map (fun w => signedField w p))).length :=
    by simpa using hl
  have h := congrArg (fun xs : List (List Int) => xs.getD r []) (FFTMatrix.rows_references hp)
  rw [List.getD_eq_getElem _ _ hx, List.getD_eq_getElem _ _ ht,
    List.getElem_map, List.getElem_map] at h
  unfold rowAt laneWords packetAt
  rw [List.getD_eq_getElem _ _ hs, List.getD_eq_getElem _ _ hl]
  exact h

private theorem enough_reference {p r i : ℕ} (hp : p < 7) (hr : r < 512)
    (hj : r + 512*i < gridCells) : i < (rowAt p r).reference.length := by
  have hc := of_decide_eq_true
    (List.all_eq_true.mp (FFTMatrix.rows_covers hp) (rowAt p r) (row_at_mem hp hr))
  rw [row_at_index hp hr] at hc
  change r + 512*i < 125242 at hj
  omega

theorem output_matches_horner {p j : ℕ} (hp : p < 7) (hj : j < gridCells) :
    ((output p j).value (2^60)).im = (signedField (checkedGridCell j hj).word p : ℝ)/(2:ℝ)^60 := by
  have hr : j%512 < 512 := Nat.mod_lt _ (by decide)
  have hd := Nat.mod_add_div j 512
  have hi := enough_reference hp hr (hd ▸ show j < gridCells from hj)
  have hl : j/512 < (laneWords (j%512)).length := by
    rwa [row_at_reference hp hr, List.length_map] at hi
  have hm : j/512 < ((laneWords (j%512)).map (fun w => signedField w p)).length := by
    simpa using hl
  unfold output adjustedOutput Fixed.value
  simp only [checkedGridCell_word, row_at_reference hp hr, Nat.cast_pow, Nat.cast_ofNat]
  rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hl, List.getElem_map]

theorem numeric_enclosure {p j : ℕ} (hp : p < 7) (hj : j < gridCells) :
    ‖radixDFT 262144 (root 18) (fun k => (input p k).value (2^60)) j
      - (output p j).value (2^60)‖ ≤ transformError := by
  let r := j%512
  let i := j/512
  have hr : r < 512 := Nat.mod_lt _ (by decide)
  have hd : r + 512*i = j := Nat.mod_add_div j 512
  have hi : i < 512 := by
    change j / 512 < 512
    change j < 125242 at hj
    omega
  have hR := List.all_eq_true.mp (FFTMatrix.rows_checked hp) (rowAt p r) (row_at_mem hp hr)
  have h := enclosedFixedDFT geometry (FFTMatrix.columns p) (rowAt p r)
    geometry_scale geometry_levels geometry_twiddle geometry_crossSeed
    (FFTMatrix.columns_size hp) (FFTMatrix.columns_checked hp) hR
    (by rw [row_at_index hp hr]; exact hr) hi
    (enough_reference hp hr (hd ▸ show j < gridCells from hj))
  rw [row_at_index hp hr, hd] at h
  exact h

#print axioms output_matches_horner
#print axioms numeric_enclosure

end MertensFullGrid.Fast
