module

@[expose] public section

namespace MertensFullGrid

abbrev bracketScale : Nat := 10^8
abbrev budgetScale : Nat := 10^15

def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

def massLoUnits (lo hi : Nat) : Nat := 4*bracketScale*budgetScale/(lo+hi)
def massHiUnits (lo hi : Nat) : Nat := ceilDiv (4*bracketScale*budgetScale) (lo+hi)
def bracketPenaltyUnits (lo : Nat) : Nat :=
  ceilDiv (2*bracketScale^2*budgetScale) (lo^2) + ceilDiv (4*budgetScale) 1550001

def bracketBudget (rows : List Nat) : Nat × Nat × Nat :=
  rows.foldl (fun (massLo, massHi, penalty) row =>
    let lo := row % 2^43
    let hi := row / 2^43
    (massLo+massLoUnits lo hi, massHi+massHiUnits lo hi, penalty+bracketPenaltyUnits lo))
    (0, 0, 0)

end MertensFullGrid
