module

public import Init

@[expose] public section

namespace MertensFullGrid.Coeff

abbrev scale : Nat := 2^60
abbrev denominator : Nat := 200000000
abbrev originNum : Int := 36685852039584984788
abbrev halfPiNum : Int := 1811004864519280711

abbrev Pair := Int × Int

def add (a b : Pair) : Pair := (a.1+b.1, a.2+b.2)

def rotate (q : Nat) (z : Pair) : Pair :=
  match q % 4 with
  | 0 => z
  | 1 => (-z.2, z.1)
  | 2 => (-z.1, -z.2)
  | _ => (z.2, -z.1)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def gammaCode (w : Nat) : Nat := w % 2^44
def bin (w : Nat) : Nat := w / 2^44 % 2^15
def turns (w : Nat) : Nat := w / 2^59

def phaseNum (w : Nat) : Int :=
  (gammaCode w : Int) * originNum / denominator -
    ((bin w : Int) + turns w)*halfPiNum

def residualNum (w : Nat) : Int :=
  (gammaCode w : Int) * scale / denominator - (bin w : Int)*(2*halfPiNum)

def rowGuard (w : Nat) : Bool :=
  decide (denominator ≤ gammaCode w ∧ gammaCode w ≤ 52000*denominator ∧
    bin w < 16400 ∧ turns w < 2000000 ∧
    (phaseNum w).natAbs ≤ scale ∧ (residualNum w).natAbs ≤ 1570797*scale/1000000)

def phaseTerm (x : Int) (j : Nat) : Pair :=
  let u := (x^j * scale) / ((scale : Int)^j * factorial j)
  rotate j (u, 0)

/-- The rational Taylor series is rounded one term at a time. Its numerators
are small enough for bounded arithmetic batches. -/
def phaseApprox (w : Nat) : Pair :=
  let x := phaseNum w
  rotate (turns w) ((List.range 12).foldl (fun acc j => add acc (phaseTerm x j)) (0, 0))

def moment (w p : Nat) : Pair :=
  let z := rotate p (phaseApprox w)
  let a := 2 * (denominator : Int) * (residualNum w)^p
  let b := (gammaCode w : Int) * (scale : Int)^p * factorial p
  (z.1*a/b,z.2*a/b)

def l1Distance (left right : Pair) : Nat :=
  (left.1-right.1).natAbs + (left.2-right.2).natAbs

def bucketMoment (ws : List Nat) (p : Nat) : Pair :=
  ws.foldl (fun acc w => add acc (moment w p)) (0, 0)

def bucketGuard (m : Nat) (words : List Nat) : Bool :=
  words.all (fun w => decide (bin w = m) && rowGuard w)

def momentGuard (words : List Nat) (p : Nat) (witness : Pair) : Bool :=
  decide (l1Distance (bucketMoment words p) witness ≤ scale/1000000)

end MertensFullGrid.Coeff
