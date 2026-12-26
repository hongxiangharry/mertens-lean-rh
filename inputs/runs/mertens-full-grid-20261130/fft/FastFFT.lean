module

public import Init

@[expose] public section

namespace MertensFullGrid.Fast

abbrev C := Int × Int

def add (a b : C) : C := (a.1+b.1,a.2+b.2)
def sub (a b : C) : C := (a.1-b.1,a.2-b.2)

def mul (s : Nat) (a b : C) : C :=
  ((a.1*b.1-a.2*b.2)/(s : Int),(a.1*b.2+a.2*b.1)/(s : Int))

def withInt {α : Type} : Int → (Int → α) → α
  | .ofNat n, k => k (.ofNat n)
  | .negSucc n, k => k (.negSucc n)

def strict {α : Type} (a : C) (k : C → α) : α :=
  withInt a.1 fun x => withInt a.2 fun y => k (x,y)

theorem strict_eq {α : Type} (a : C) (k : C → α) : strict a k = k a := by
  cases a
  rename_i x y
  cases x <;> cases y <;> rfl

def evens : List C → List C
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

def odds : List C → List C
  | [] | [_] => []
  | _ :: b :: rest => b :: odds rest

def butterfly (s : Nat) : List C → List C → List C → List C → List C
  | w :: ws, a :: as, b :: bs, negative =>
      strict (mul s w b) fun p =>
        strict (add a p) fun plus =>
          strict (sub a p) fun minus =>
            plus :: butterfly s ws as bs (minus :: negative)
  | _, _, _, negative => negative.reverse

def fft (s : Nat) (twiddle : Nat → List C) : Nat → List C → List C
  | 0, xs => [xs.headD (0,0)]
  | d+1, xs =>
      butterfly s (twiddle d) (fft s twiddle d (evens xs))
        (fft s twiddle d (odds xs)) []

def equalCoeff (a b : C) : Bool := (a.1 == b.1) && (a.2 == b.2)

def equalList : List C → List C → Bool
  | [], [] => true
  | a :: as, b :: bs => equalCoeff a b && equalList as bs
  | _, _ => false

theorem eq_of_equalList {a b : List C} (h : equalList a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [equalList]
  | cons a as ih =>
    cases b with
    | nil => simp [equalList] at h
    | cons b bs =>
      rw [equalList, Bool.and_eq_true, equalCoeff, Bool.and_eq_true] at h
      rw [ih h.2, Prod.ext (eq_of_beq h.1.1) (eq_of_beq h.1.2)]

def unpack (word : Nat) : C :=
  (((word % 2^65 : Nat) : Int)-2^64,
   (((word / 2^65) % 2^65 : Nat) : Int)-2^64)

def decode : List Nat → List C
  | [] => []
  | w :: ws => strict (unpack w) (fun v => v :: decode ws)

def powers (s : Nat) (seed : C) : Nat → C → List C
  | 0, _ => []
  | n+1, current => strict current fun v => v :: powers s seed n (mul s seed v)

def step (s : Nat) (seed : C) : Nat → C → C
  | 0, x => x
  | n+1, x => strict (mul s seed x) (step s seed n)

def cross (s n j : Nat) (seed : C) : List C :=
  let v := step s seed j ((s:Int),0)
  powers s v n ((s:Int),0)

def multiply (s : Nat) : List C → List C → List C
  | w :: ws, x :: xs => strict (mul s w x) fun v => v :: multiply s ws xs
  | _, _ => []

structure Geometry where
  scale : Nat
  levels : Nat
  twiddleWords : List (List Nat)
  crossSeed : Nat

def Geometry.width (g : Geometry) : Nat := 2^g.levels
def Geometry.twiddle (g : Geometry) (l : Nat) : List C := decode (g.twiddleWords.getD l [])
def Geometry.cross (g : Geometry) (j : Nat) : List C := Fast.cross g.scale g.width j (unpack g.crossSeed)
def Geometry.run (g : Geometry) (xs : List C) : List C := fft g.scale g.twiddle g.levels xs

structure ColumnData where
  input : List Nat
  output : Array Nat
  deriving Inhabited

def ColumnData.check (g : Geometry) (c : ColumnData) : Bool :=
  c.input.length == g.width && c.output.size == g.width &&
    equalList (g.run (decode c.input)) (decode c.output.toList)

theorem ColumnData.sound {g : Geometry} {c : ColumnData} (h : c.check g = true) :
    c.input.length = g.width ∧ c.output.size = g.width ∧
    g.run (decode c.input) = decode c.output.toList := by
  simp only [ColumnData.check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, eq_of_equalList h.2⟩

/-- Rows take their inputs from the actual columns, by definition. -/
def rowRaw (columns : List ColumnData) (j : Nat) : List C :=
  decode (columns.map (fun c => c.output.getD j 0))

def rowInput (g : Geometry) (columns : List ColumnData) (j : Nat) : List C :=
  multiply g.scale (g.cross j) (rowRaw columns j)

structure RowData where
  index : Nat
  output : List Nat
  reference : List Int
  deriving Inhabited

def referenceClose (cap : Nat) : List Int → List C → Bool
  | [], _ => true
  | r :: rs, z :: zs => (z.2-r).natAbs <= cap && referenceClose cap rs zs
  | _ :: _, [] => false

theorem referenceClose_sound {cap : Nat} {rs : List Int} {zs : List C}
    (h : referenceClose cap rs zs = true) {i : Nat} (hi : i < rs.length) :
    ((zs.getD i (0,0)).2 - rs.getD i 0).natAbs ≤ cap := by
  induction rs generalizing zs i with
  | nil => simp at hi
  | cons r rs ih =>
    cases zs with
    | nil => simp [referenceClose] at h
    | cons z zs =>
      rw [referenceClose, Bool.and_eq_true] at h
      cases i with
      | zero => exact of_decide_eq_true h.1
      | succ i => exact ih h.2 (Nat.lt_of_succ_lt_succ hi)

def RowData.check (g : Geometry) (columns : List ColumnData) (cap : Nat) (row : RowData) : Bool :=
  row.output.length == g.width &&
    equalList (g.run (rowInput g columns row.index)) (decode row.output) &&
    referenceClose cap row.reference (decode row.output)

theorem RowData.sound {g : Geometry} {cs : List ColumnData} {cap : Nat} {row : RowData}
    (h : row.check g cs cap = true) :
    row.output.length = g.width ∧
    g.run (rowInput g cs row.index) = decode row.output ∧
    ∀ i < row.reference.length,
      (((decode row.output).getD i (0,0)).2 - row.reference.getD i 0).natAbs ≤ cap := by
  simp only [RowData.check, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, eq_of_equalList h.1.2, fun _ hi => referenceClose_sound h.2 hi⟩

#print axioms ColumnData.sound
#print axioms RowData.sound

end MertensFullGrid.Fast
