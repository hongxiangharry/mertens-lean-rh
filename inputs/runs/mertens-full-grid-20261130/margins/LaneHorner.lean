import HornerBasics

namespace MertensFullGrid

abbrev laneWidth : Nat := 512
abbrev cellCount : Nat := 125242
abbrev blockWidth : Nat := 128

def laneLength (r : Nat) : Nat := if r < 314 then 245 else 244

def blockFirst (q i : Nat) : Nat := laneWidth*i + blockWidth*q
def blockStop (q i : Nat) : Nat := min (blockFirst q i + blockWidth) cellCount

/-- A single linear scan checks the index, Horner recurrence and the link to a
shared cap list. The second FFT pass uses the same list of words. -/
def laneCheck (r i : Nat) : List Nat → List Int → Bool
  | [], _ => true
  | _ :: _, [] => false
  | w :: ws, c :: cs =>
    decide (w / 2^(65*8) = r+laneWidth*i) &&
      (packedAccept 262144 w && (decide (signedField w 7 = c) && laneCheck r (i+1) ws cs))

theorem laneCheck_get {r i : Nat} {words : List Nat} {caps : List Int}
    (h : laneCheck r i words caps = true) (k : Nat) (hk : k < words.length) :
    let w := words.getD k 0
    w / 2^(65*8) = r+laneWidth*(i+k) ∧ packedAccept 262144 w = true ∧
      signedField w 7 = caps.getD k 0 ∧ k < caps.length := by
  induction words generalizing caps i k with
  | nil => simp at hk
  | cons w ws ih =>
    cases caps with
    | nil => simp [laneCheck] at h
    | cons c cs =>
      simp only [laneCheck, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases k with _ | k
      · simp only [Nat.add_zero, List.getD_cons_zero, List.length_cons]
        exact ⟨h.1, h.2.1, h.2.2.1, Nat.zero_lt_succ _⟩
      · have hk' : k < ws.length := Nat.lt_of_succ_lt_succ hk
        have hh := ih h.2.2.2 k hk'
        simp only [List.getD_cons_succ, List.length_cons]
        have he : i+(k+1) = (i+1)+k := by omega
        rw [he]
        exact ⟨hh.1, hh.2.1, hh.2.2.1, Nat.succ_lt_succ hh.2.2.2⟩

structure CheckedLane (capLists : Nat → List Int) (r : Nat) where
  words : List Nat
  size_eq : words.length = laneLength r
  checks : laneCheck r 0 words (capLists (r/blockWidth)) = true

#print axioms laneCheck_get

end MertensFullGrid
