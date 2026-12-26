module
public import Init
@[expose] public section

namespace MertensFullGrid.LeftCoeff

abbrev scale : Nat := 2^60
abbrev ampScale : Nat := 2^128
abbrev denominator : Nat := 200000000
abbrev halfPiNum : Int := 1811004864519280711
abbrev twoPiNum : Int := 7244019458077122842

abbrev Pair := Int × Int

def add (a b : Pair) : Pair := (a.1 + b.1, a.2 + b.2)

def rotate (q : Nat) (z : Pair) : Pair :=
  match q % 4 with
  | 0 => z
  | 1 => (-z.2, z.1)
  | 2 => (-z.1, -z.2)
  | _ => (z.2, -z.1)

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * factorial n

def ampCoeffs : List Int :=
  (List.range 32).map fun m =>
    (if m % 2 == 0 then 1 else -1) * (24 * (2 * m + 2) * (ampScale : Int)) / (factorial (m + 4) : Int)

def ampCMul (a b : Pair) : Pair :=
  ((a.1 * b.1 - a.2 * b.2) / (ampScale : Int), (a.1 * b.2 + a.2 * b.1) / (ampScale : Int))

def ampCDiv (a b : Pair) : Pair :=
  let d := b.1 * b.1 + b.2 * b.2
  (((a.1 * b.1 + a.2 * b.2) * (ampScale : Int)) / d, ((a.2 * b.1 - a.1 * b.2) * (ampScale : Int)) / d)

def ampPoly (gCode : Nat) : Pair :=
  let a : Pair :=
    ((486 : Int) * (ampScale : Int) / 200000000,
     (486 : Int) * (gCode : Int) * (ampScale : Int) / ((100000000 : Int) * denominator))
  let z : Pair :=
    ((ampScale : Int) / 2, (gCode : Int) * (ampScale : Int) / denominator)
  let s := ampCoeffs.reverse.foldl (fun acc c => add (c, 0) (ampCMul a acc)) (0, 0)
  let q := ampCDiv s z
  (q.1 / (2^68 : Int), q.2 / (2^68 : Int))

def l1Distance (left right : Pair) : Nat :=
  (left.1 - right.1).natAbs + (left.2 - right.2).natAbs

def cmul (a b : Pair) : Pair :=
  ((a.1 * b.1 - a.2 * b.2) / (scale : Int), (a.1 * b.2 + a.2 * b.1) / (scale : Int))

-- Word packing for a zero in a band:
-- gCode < 2^48, bin < 2^18, turns < 2^26
def gammaCode (w : Nat) : Nat := w % 2^48
def bin (w : Nat) : Nat := w / 2^48 % 2^18
def turns (w : Nat) : Nat := w / 2^66

def phaseNum (originNum centerNum : Int) (w : Nat) : Int :=
  (gammaCode w : Int) * originNum / denominator -
    ((bin w : Int) * twoPiNum * centerNum) / (scale : Int) -
    (turns w : Int) * halfPiNum

def residualNum (w : Nat) : Int :=
  (gammaCode w : Int) * scale / denominator - (bin w : Int) * twoPiNum

def rowGuard (originNum centerNum : Int) (w : Nat) : Bool :=
  decide (10 * denominator ≤ gammaCode w ∧ gammaCode w ≤ 1200000 * denominator ∧
    bin w < 180250 ∧ turns w < 40000000 ∧
    (phaseNum originNum centerNum w).natAbs ≤ scale ∧
    (residualNum w).natAbs ≤ 3142000 * scale / 1000000)

def phaseTerm (x : Int) (j : Nat) : Pair :=
  let u := (x^j * scale) / ((scale : Int)^j * factorial j)
  rotate j (u, 0)

def phaseApprox (originNum centerNum : Int) (w : Nat) : Pair :=
  let x := phaseNum originNum centerNum w
  rotate (turns w) ((List.range 14).foldl (fun acc j => add acc (phaseTerm x j)) (0, 0))

def moment (originNum centerNum : Int) (amp : Pair) (w p : Nat) : Pair :=
  let z := rotate p (cmul amp (phaseApprox originNum centerNum w))
  let a := (residualNum w)^p
  let b := (scale : Int)^p * factorial p
  (z.1 * a / b, z.2 * a / b)

def bucketMoment (originNum centerNum : Int) (items : List (Nat × Pair)) (p : Nat) : Pair :=
  items.foldl (fun acc (w, amp) => add acc (moment originNum centerNum amp w p)) (0, 0)

def bucketGuard (originNum centerNum : Int) (m : Nat) (items : List (Nat × Pair)) : Bool :=
  items.all (fun (w, amp) => decide (bin w = m) && rowGuard originNum centerNum w &&
    decide (l1Distance (ampPoly (gammaCode w)) amp ≤ scale / 10000000000))

def momentGuard (originNum centerNum : Int) (items : List (Nat × Pair)) (p : Nat) (witness : Pair) : Bool :=
  decide (l1Distance (bucketMoment originNum centerNum items p) witness ≤ scale / 10000000000)

end MertensFullGrid.LeftCoeff
