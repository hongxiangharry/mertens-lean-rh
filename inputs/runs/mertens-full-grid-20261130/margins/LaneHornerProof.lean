import HornerCapsLiterals
import MiddleBand

namespace MertensFullGrid

def capsCheck (q i : ℕ) : List ℤ → Bool
  | [] => true
  | c :: cs => decide (midpointCapGood (blockFirst q i) (blockStop q i) c) &&
      capsCheck q (i+1) cs

theorem capsCheck_get {q i : ℕ} {caps : List ℤ}
    (h : capsCheck q i caps = true) (k : ℕ) (hk : k < caps.length) :
    midpointCapGood (blockFirst q (i+k)) (blockStop q (i+k)) (caps.getD k 0) := by
  induction caps generalizing i k with
  | nil => simp at hk
  | cons a as ih =>
    simp only [capsCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      simp only [List.getD_cons_succ, show i+(k+1) = (i+1)+k by omega]
      exact ih h.2 k (Nat.lt_of_succ_lt_succ hk)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem caps_checked (q : ℕ) (hq : q < 4) : capsCheck q 0 (classCaps q) = true := by
  interval_cases q <;> decide +kernel

theorem laneLength_cover {r i : ℕ} (hr : r < laneWidth) (hj : r+laneWidth*i < gridCells) :
    i < laneLength r := by
  simp only [laneWidth, gridCells] at hr hj
  unfold laneLength
  split <;> omega

def CheckedLane.toCell {r i : ℕ} (L : CheckedLane classCaps r)
    (hr : r < laneWidth) (hj : r+laneWidth*i < gridCells) :
    CheckedCell (r+laneWidth*i) := by
  have hi : i < L.words.length := L.size_eq ▸ laneLength_cover hr hj
  have h := laneCheck_get L.checks i hi
  let q := r / blockWidth
  have hr' : r < 512 := hr
  have hq : q < 4 := by change r/128 < 4; omega
  refine ⟨L.words.getD i 0, blockFirst q i, blockStop q i, ?_, ?_, ?_, ?_, h.2.1, ?_⟩
  · simpa only [Nat.zero_add] using h.1
  · change 512*i + 128*(r/128) ≤ r+512*i
    omega
  · apply Nat.lt_min.2
    refine ⟨?_, hj⟩
    change r+512*i < 512*i+128*(r/128)+128
    omega
  · unfold blockStop
    exact Nat.min_le_right _ _
  · rw [h.2.2.1]
    simpa only [Nat.zero_add] using capsCheck_get (caps_checked q hq) i h.2.2.2

@[simp] theorem CheckedLane.toCell_word {r i : ℕ} (L : CheckedLane classCaps r)
    (hr : r < laneWidth) (hj : r+laneWidth*i < gridCells) :
    (L.toCell hr hj).word = L.words.getD i 0 := rfl

#print axioms caps_checked
#print axioms CheckedLane.toCell

end MertensFullGrid
