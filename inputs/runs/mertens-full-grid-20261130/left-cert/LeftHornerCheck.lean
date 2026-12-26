module
public import HornerBasics
@[expose] public section

namespace MertensFullGrid.LeftCert

open MertensFullGrid

def horner7 (n : Nat) (v : Int) (a0 a1 a2 a3 a4 a5 a6 : Int) : Int :=
  a0 + (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + 0 * v / (n : Int)) * v / (n : Int)) * v / (n : Int)) * v / (n : Int)) * v / (n : Int)) * v / (n : Int)) * v / (n : Int)

theorem horner7_eq (n : Nat) (v : Int) (a : Nat → Int) :
    hornerInt n v 7 a = horner7 n v (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6) := by
  rfl

def checkRowHornerAux (width n centerInt loCell hiCell : Nat) (cap : Int) (j : Nat) :
    Nat → List Int → List Int → List Int → List Int → List Int → List Int → List Int → Bool
  | _, [], [], [], [], [], [], [] => true
  | i, a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, a4 :: t4, a5 :: t5, a6 :: t6 =>
    let k : Nat := j + width * i
    let ok : Bool :=
      if loCell ≤ k && k < hiCell then
        let v : Int := (k : Int) - (centerInt : Int)
        decide (horner7 n v a0 a1 a2 a3 a4 a5 a6 ≤ cap)
      else
        true
    ok && checkRowHornerAux width n centerInt loCell hiCell cap j (i + 1) t0 t1 t2 t3 t4 t5 t6
  | _, _, _, _, _, _, _, _ => false

def checkRowHorner (width n centerInt loCell hiCell : Nat) (cap : Int) (j : Nat)
    (r0 r1 r2 r3 r4 r5 r6 : List Int) : Bool :=
  checkRowHornerAux width n centerInt loCell hiCell cap j 0 r0 r1 r2 r3 r4 r5 r6

def refAt (r0 r1 r2 r3 r4 r5 r6 : List Int) (i p : Nat) : Int :=
  match p with
  | 0 => r0.getD i 0
  | 1 => r1.getD i 0
  | 2 => r2.getD i 0
  | 3 => r3.getD i 0
  | 4 => r4.getD i 0
  | 5 => r5.getD i 0
  | 6 => r6.getD i 0
  | _ => 0

private theorem checkRowHornerAux_sound (width n centerInt loCell hiCell : Nat) (cap : Int) (j : Nat) :
    ∀ (base : Nat) (r0 r1 r2 r3 r4 r5 r6 : List Int),
      checkRowHornerAux width n centerInt loCell hiCell cap j base r0 r1 r2 r3 r4 r5 r6 = true →
      (r1.length = r0.length ∧ r2.length = r0.length ∧ r3.length = r0.length ∧
       r4.length = r0.length ∧ r5.length = r0.length ∧ r6.length = r0.length) ∧
      ∀ i < r0.length,
        loCell ≤ j + width * (base + i) →
        j + width * (base + i) < hiCell →
        hornerInt n (((j + width * (base + i) : Nat) : Int) - (centerInt : Int)) 7
          (refAt r0 r1 r2 r3 r4 r5 r6 i) ≤ cap
  | _, [], [], [], [], [], [], [], _ => by
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun i hi => by simp at hi⟩
  | base, a0 :: t0, a1 :: t1, a2 :: t2, a3 :: t3, a4 :: t4, a5 :: t5, a6 :: t6, h => by
    simp only [checkRowHornerAux, Bool.and_eq_true] at h
    obtain ⟨hlen, hrec⟩ := checkRowHornerAux_sound width n centerInt loCell hiCell cap j (base + 1) t0 t1 t2 t3 t4 t5 t6 h.2
    refine ⟨⟨by simp [hlen.1], by simp [hlen.2.1], by simp [hlen.2.2.1],
      by simp [hlen.2.2.2.1], by simp [hlen.2.2.2.2.1], by simp [hlen.2.2.2.2.2]⟩, ?_⟩
    intro i hi hlo hhi
    cases i with
    | zero =>
      simp only [Nat.add_zero] at hlo hhi
      have h1 := h.1
      simp only [decide_eq_true hlo, decide_eq_true hhi, and_self, ite_true, decide_eq_true_eq] at h1
      simpa [horner7_eq, refAt, Nat.add_zero] using h1
    | succ i =>
      have hi' : i < t0.length := by simpa using hi
      have hidx : base + (i + 1) = (base + 1) + i := by omega
      rw [hidx] at hlo hhi ⊢
      simpa [horner7_eq, refAt] using hrec i hi' hlo hhi
  | _, [], _ :: _, _, _, _, _, _, h => by simp [checkRowHornerAux] at h
  | _, [], [], _ :: _, _, _, _, _, h => by simp [checkRowHornerAux] at h
  | _, [], [], [], _ :: _, _, _, _, h => by simp [checkRowHornerAux] at h
  | _, [], [], [], [], _ :: _, _, _, h => by simp [checkRowHornerAux] at h
  | _, [], [], [], [], [], _ :: _, _, h => by simp [checkRowHornerAux] at h
  | _, [], [], [], [], [], [], _ :: _, h => by simp [checkRowHornerAux] at h
  | _, _ :: _, [], _, _, _, _, _, h => by simp [checkRowHornerAux] at h
  | _, _ :: _, _ :: _, [], _, _, _, _, h => by simp [checkRowHornerAux] at h
  | _, _ :: _, _ :: _, _ :: _, [], _, _, _, h => by simp [checkRowHornerAux] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, h => by simp [checkRowHornerAux] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], _, h => by simp [checkRowHornerAux] at h
  | _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, _ :: _, [], h => by simp [checkRowHornerAux] at h

theorem checkRowHorner_sound {width n centerInt loCell hiCell : Nat} {cap : Int} {j : Nat}
    {r0 r1 r2 r3 r4 r5 r6 : List Int}
    (h : checkRowHorner width n centerInt loCell hiCell cap j r0 r1 r2 r3 r4 r5 r6 = true) :
    (r1.length = r0.length ∧ r2.length = r0.length ∧ r3.length = r0.length ∧
     r4.length = r0.length ∧ r5.length = r0.length ∧ r6.length = r0.length) ∧
    ∀ i < r0.length,
      loCell ≤ j + width * i →
      j + width * i < hiCell →
      hornerInt n (((j + width * i : Nat) : Int) - (centerInt : Int)) 7
        (refAt r0 r1 r2 r3 r4 r5 r6 i) ≤ cap := by
  simpa [Nat.zero_add] using checkRowHornerAux_sound width n centerInt loCell hiCell cap j 0 r0 r1 r2 r3 r4 r5 r6 h

#print axioms checkRowHorner_sound

end MertensFullGrid.LeftCert
