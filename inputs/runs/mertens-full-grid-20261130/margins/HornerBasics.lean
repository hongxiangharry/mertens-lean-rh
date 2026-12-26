namespace MertensFullGrid

def hornerInt (n : Nat) (v : Int) : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | terms+1, a => a 0 + hornerInt n v terms (fun i => a (i+1)) * v / (n : Int)

structure HornerRow where
  index : Nat
  coefficients : Array Int
  cap : Int

def HornerRow.accept (N : Nat) (row : HornerRow) : Bool :=
  decide (hornerInt N (2*(row.index : Int)-(N/2 : Nat)) 7
    (fun i => row.coefficients.getD i 0) ≤ row.cap)

theorem hornerRows_sound {N : Nat} {rows : List HornerRow}
    (h : rows.all (HornerRow.accept N) = true) {row : HornerRow} (hr : row ∈ rows) :
    hornerInt N (2*(row.index : Int)-(N/2 : Nat)) 7
      (fun i => row.coefficients.getD i 0) ≤ row.cap := by
  exact of_decide_eq_true (List.all_eq_true.mp h row hr)

#print axioms hornerRows_sound

/-- A word has eight signed 65-bit fields followed by the grid index. -/
def signedField (word i : Nat) : Int :=
  (((word / 2^(65*i)) % 2^65 : Nat) : Int) - 2^64

def packedHorner (N word : Nat) : Int :=
  hornerInt N (2*(word / 2^(65*8) : Nat)-(N/2 : Nat)) 7 (signedField word)

def packedAccept (N word : Nat) : Bool := decide (packedHorner N word ≤ signedField word 7)

theorem packedRows_sound {N : Nat} {rows : List Nat}
    (h : rows.all (packedAccept N) = true) {word : Nat} (hr : word ∈ rows) :
    packedHorner N word ≤ signedField word 7 := by
  exact of_decide_eq_true (List.all_eq_true.mp h word hr)

#print axioms packedRows_sound

end MertensFullGrid
