import HornerPackets
import LaneHornerProof

namespace MertensFullGrid

set_option maxRecDepth 20000

def packetAt (r : ℕ) : Σ r : ℕ, CheckedLane classCaps r :=
  packets.getD r ⟨0, HornerLane000.certified⟩

/-- Shared by the second FFT pass and the analytic grid theorem. -/
def laneWords (r : ℕ) : List ℕ := (packetAt r).2.words

theorem packetAt_key {r : ℕ} (hr : r < 512) : (packetAt r).1 = r := by
  have hp : r < packets.length := by rwa [packetCount]
  have hm : r < (packets.map Sigma.fst).length := by simpa using hp
  have hg : r < (List.range 512).length := by simpa
  have h := congrArg (fun xs : List ℕ => xs.getD r 0) packetKeys
  rw [List.getD_eq_getElem _ _ hm, List.getD_eq_getElem _ _ hg, List.getElem_map, List.getElem_range] at h
  unfold packetAt
  rw [List.getD_eq_getElem _ _ hp]
  exact h

theorem packet_index_decomp (j : ℕ) : (packetAt (j%512)).1 + 512*(j/512) = j := by
  rw [packetAt_key (Nat.mod_lt j (by decide))]
  exact Nat.mod_add_div j 512

def checkedGridCell (j : ℕ) (hj : j < gridCells) : CheckedCell j :=
  packet_index_decomp j ▸ (packetAt (j%512)).2.toCell
    (by rw [packetAt_key (Nat.mod_lt j (by decide))]; exact Nat.mod_lt _ (by decide))
    (Eq.mpr (congrArg (fun k : ℕ => k < gridCells) (packet_index_decomp j)) hj)

private theorem word_cast {a b : ℕ} (h : a = b) (C : CheckedCell a) :
    (h ▸ C).word = C.word := by cases h; rfl

theorem checkedGridCell_word (j : ℕ) (hj : j < gridCells) :
    (checkedGridCell j hj).word = (laneWords (j%512)).getD (j/512) 0 := by
  unfold checkedGridCell
  rw [word_cast, CheckedLane.toCell_word]
  rfl

theorem checkedGridCell_word_lane {r i : ℕ} (hr : r < 512)
    (hj : r + 512*i < gridCells) :
    (checkedGridCell (r+512*i) hj).word = (laneWords r).getD i 0 := by
  rw [checkedGridCell_word, show (r+512*i)%512 = r by omega,
    show (r+512*i)/512 = i by omega]

#print axioms checkedGridCell
#print axioms checkedGridCell_word_lane

end MertensFullGrid
