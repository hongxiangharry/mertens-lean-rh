import LinearReplay

namespace MertensFullGrid

open MertensAdaptive

def equalFixed (a b : Fixed) : Bool :=
  (a.re == b.re) && (a.im == b.im)

private theorem equalFixed_eq {a b : Fixed} (h : equalFixed a b = true) : a = b := by
  rw [equalFixed, Bool.and_eq_true] at h
  cases a
  cases b
  congr
  exact eq_of_beq h.1
  exact eq_of_beq h.2

def equalList : List Fixed → List Fixed → Bool
  | [], [] => true
  | a :: as, b :: bs => equalFixed a b && equalList as bs
  | _, _ => false

theorem eq_of_equalList {a b : List Fixed} (h : equalList a b = true) : a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [equalList]
  | cons a as ih =>
      cases b with
      | nil => simp [equalList] at h
      | cons b bs =>
          rw [equalList, Bool.and_eq_true] at h
          rw [equalFixed_eq h.1, ih h.2]

#print axioms eq_of_equalList

end MertensFullGrid
