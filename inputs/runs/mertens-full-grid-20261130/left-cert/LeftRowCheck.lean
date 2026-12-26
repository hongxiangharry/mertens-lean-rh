module
public import FastFFT
@[expose] public section

namespace MertensFullGrid.LeftCert

open MertensFullGrid.Fast

def leftReferenceRealClose (cap : Nat) (refs : List Int) (zs : List C) : Bool :=
  referenceClose cap refs (zs.map Prod.swap)

theorem leftReferenceRealClose_sound {cap : Nat} {refs : List Int} {zs : List C}
    (h : leftReferenceRealClose cap refs zs = true) {i : Nat} (hi : i < refs.length) :
    ((zs.getD i (0,0)).1 - refs.getD i 0).natAbs ≤ cap := by
  have he : ((zs.map Prod.swap).getD i (0,0)).2 = (zs.getD i (0,0)).1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases zs[i]? <;> rfl
  have hp := referenceClose_sound h hi
  rwa [he] at hp

def leftRowCheck (g : Geometry) (columns : List ColumnData) (cap : Nat) (row : RowData) : Bool :=
  row.output.length == g.width &&
    equalList (g.run (rowInput g columns row.index)) (decode row.output) &&
    leftReferenceRealClose cap row.reference (decode row.output)

theorem leftRowCheck_sound {g : Geometry} {cs : List ColumnData} {cap : Nat} {row : RowData}
    (h : leftRowCheck g cs cap row = true) :
    row.output.length = g.width ∧
    g.run (rowInput g cs row.index) = decode row.output ∧
    ∀ i < row.reference.length,
      (((decode row.output).getD i (0,0)).1 - row.reference.getD i 0).natAbs ≤ cap := by
  simp only [leftRowCheck, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, eq_of_equalList h.1.2, fun _ hi => leftReferenceRealClose_sound h.2 hi⟩

def rowInputFrom (g : Geometry) (raw : List Nat) (j : Nat) : List C :=
  multiply g.scale (g.cross j) (decode raw)

def leftRowCheckFast (g : Geometry) (raw : List Nat) (cap : Nat) (row : RowData) : Bool :=
  row.output.length == g.width &&
    equalList (g.run (rowInputFrom g raw row.index)) (decode row.output) &&
    leftReferenceRealClose cap row.reference (decode row.output)

theorem leftRowCheck_of_fast {g : Geometry} {cs : List ColumnData} {raw : List Nat}
    {cap : Nat} {row : RowData}
    (hraw : cs.map (fun c => c.output.getD row.index 0) = raw)
    (h : leftRowCheckFast g raw cap row = true) :
    leftRowCheck g cs cap row = true := by
  unfold leftRowCheck rowInput rowRaw
  rw [hraw]
  exact h

inductive RowTree where
  | leaf (xs : List Nat)
  | node (l r : RowTree)
  deriving BEq, DecidableEq

def RowTree.get : Nat → RowTree → Nat → List Nat
  | 0, .leaf xs, _ => xs
  | d + 1, .node l r, j =>
    if j < 2^d then l.get d j else r.get d (j - 2^d)
  | _, _, _ => []

def RowTree.toList : RowTree → List (List Nat)
  | .leaf xs => [xs]
  | .node l r => l.toList ++ r.toList

def RowTree.isPerfect : Nat → RowTree → Bool
  | 0, .leaf _ => true
  | d + 1, .node l r => l.isPerfect d && r.isPerfect d
  | _, _ => false

theorem RowTree.toList_length {d : Nat} {t : RowTree} (hp : t.isPerfect d = true) :
    t.toList.length = 2^d := by
  induction d generalizing t with
  | zero => cases t <;> simp_all [isPerfect, toList]
  | succ d ih =>
    cases t with
    | leaf _ => simp [isPerfect] at hp
    | node l r =>
      simp only [isPerfect, Bool.and_eq_true] at hp
      simp [toList, ih hp.1, ih hp.2, Nat.pow_succ, Nat.mul_two]

theorem RowTree.get_eq_toList_getD {d : Nat} {t : RowTree} (hp : t.isPerfect d = true)
    {j : Nat} (hj : j < 2^d) :
    t.get d j = t.toList.getD j [] := by
  induction d generalizing t j with
  | zero =>
    cases t with
    | leaf xs =>
      have hj0 : j = 0 := by omega
      subst hj0; simp [get, toList]
    | node _ _ => simp [isPerfect] at hp
  | succ d ih =>
    cases t with
    | leaf _ => simp [isPerfect] at hp
    | node l r =>
      simp only [isPerfect, Bool.and_eq_true] at hp
      simp only [get, toList]
      have hl : l.toList.length = 2^d := toList_length hp.1
      split
      · rename_i hlt
        rw [ih hp.1 hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega)]
      · rename_i hge
        have hsub : j - 2^d < 2^d := by rw [Nat.pow_succ, Nat.mul_two] at hj; omega
        rw [ih hp.2 hsub, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by omega), hl]

def peelHeads : List (List Nat) → List Nat × List (List Nat)
  | [] => ([], [])
  | [] :: xs => let p := peelHeads xs; (0 :: p.1, [] :: p.2)
  | (a :: as) :: xs => let p := peelHeads xs; (a :: p.1, as :: p.2)

theorem peelHeads_fst (xss : List (List Nat)) :
    (peelHeads xss).1 = xss.map (fun xs => xs.getD 0 0) := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    cases xs <;> simp [peelHeads, ih]

theorem peelHeads_snd (xss : List (List Nat)) :
    (peelHeads xss).2 = xss.map List.tail := by
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
    cases xs <;> simp [peelHeads, ih]

def transposeCols : Nat → List (List Nat) → List (List Nat)
  | 0, _ => []
  | n + 1, xss =>
    let p := peelHeads xss
    p.1 :: transposeCols n p.2

theorem transposeCols_getD (n : Nat) (xss : List (List Nat)) {j : Nat} (hj : j < n) :
    (transposeCols n xss).getD j [] = xss.map (fun xs => xs.getD j 0) := by
  induction n generalizing xss j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp [transposeCols, peelHeads_fst]
    | succ j =>
      simp only [transposeCols, List.getD_cons_succ]
      rw [ih (peelHeads xss).2 (by omega), peelHeads_snd, List.map_map]
      congr 1
      funext xs
      cases xs <;> rfl

theorem array_getD_eq_toList_getD (a : Array Nat) (j : Nat) :
    a.getD j 0 = a.toList.getD j 0 := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem rowTree_slice_eq {d : Nat} {cs : List ColumnData} {t : RowTree}
    (h : (t.isPerfect d && (t.toList == transposeCols (2^d) (cs.map (fun c => c.output.toList)))) = true)
    {j : Nat} (hj : j < 2^d) :
    cs.map (fun c => c.output.getD j 0) = t.get d j := by
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [RowTree.get_eq_toList_getD h.1 hj, h.2, transposeCols_getD (2^d) _ hj, List.map_map]
  congr 1
  funext c
  exact array_getD_eq_toList_getD c.output j

end MertensFullGrid.LeftCert
