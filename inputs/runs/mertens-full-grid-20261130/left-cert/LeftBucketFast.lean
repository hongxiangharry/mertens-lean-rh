module
public import LeftCoeffFast
@[expose] public section

namespace MertensFullGrid.LeftCoeff

/-- Unrolled 14-term phase Taylor series with iterative `x^j` and `scale^j`, avoiding `Int.pow` and `factorial`. -/
def phaseSeriesFast (x : Int) : Pair :=
  let s : Int := (scale : Int)
  let t0 : Int := s
  let acc0 : Pair := (t0, 0)
  let x1 := x; let s1 := s
  let acc1 := add acc0 (0, x1 * s / s1)
  let x2 := x1 * x; let s2 := s1 * s
  let acc2 := add acc1 (-(x2 * s / (s2 * 2)), 0)
  let x3 := x2 * x; let s3 := s2 * s
  let acc3 := add acc2 (0, -(x3 * s / (s3 * 6)))
  let x4 := x3 * x; let s4 := s3 * s
  let acc4 := add acc3 (x4 * s / (s4 * 24), 0)
  let x5 := x4 * x; let s5 := s4 * s
  let acc5 := add acc4 (0, x5 * s / (s5 * 120))
  let x6 := x5 * x; let s6 := s5 * s
  let acc6 := add acc5 (-(x6 * s / (s6 * 720)), 0)
  let x7 := x6 * x; let s7 := s6 * s
  let acc7 := add acc6 (0, -(x7 * s / (s7 * 5040)))
  let x8 := x7 * x; let s8 := s7 * s
  let acc8 := add acc7 (x8 * s / (s8 * 40320), 0)
  let x9 := x8 * x; let s9 := s8 * s
  let acc9 := add acc8 (0, x9 * s / (s9 * 362880))
  let x10 := x9 * x; let s10 := s9 * s
  let acc10 := add acc9 (-(x10 * s / (s10 * 3628800)), 0)
  let x11 := x10 * x; let s11 := s10 * s
  let acc11 := add acc10 (0, -(x11 * s / (s11 * 39916800)))
  let x12 := x11 * x; let s12 := s11 * s
  let acc12 := add acc11 (x12 * s / (s12 * 479001600), 0)
  let x13 := x12 * x; let s13 := s12 * s
  add acc12 (0, x13 * s / (s13 * 6227020800))

private theorem int_tdiv_one (a : Int) : a / (1 : Int) = a := Int.ediv_one a

private theorem phaseTerm_eq_unrolled (x : Int) :
    (List.range 14).foldl (fun acc j => add acc (phaseTerm x j)) (0, 0) = phaseSeriesFast x := by
  have hrange : List.range 14 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] := by decide
  rw [hrange]
  simp only [List.foldl_cons, List.foldl_nil, phaseSeriesFast, phaseTerm, rotate,
    Int.pow_succ, Int.pow_zero, Int.one_mul, add, Int.zero_add, Int.add_zero, Int.neg_zero]
  have hf :
      (factorial 0 : Int) = 1 ∧ (factorial 1 : Int) = 1 ∧ (factorial 2 : Int) = 2 ∧
      (factorial 3 : Int) = 6 ∧ (factorial 4 : Int) = 24 ∧ (factorial 5 : Int) = 120 ∧
      (factorial 6 : Int) = 720 ∧ (factorial 7 : Int) = 5040 ∧ (factorial 8 : Int) = 40320 ∧
      (factorial 9 : Int) = 362880 ∧ (factorial 10 : Int) = 3628800 ∧ (factorial 11 : Int) = 39916800 ∧
      (factorial 12 : Int) = 479001600 ∧ (factorial 13 : Int) = 6227020800 := by decide
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.1,
    hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2.2,
    Int.mul_one, int_tdiv_one]

def phaseApproxFast (originNum centerNum : Int) (w : Nat) : Pair :=
  rotate (turns w) (phaseSeriesFast (phaseNum originNum centerNum w))

theorem phaseApproxFast_eq (originNum centerNum : Int) (w : Nat) :
    phaseApproxFast originNum centerNum w = phaseApprox originNum centerNum w := by
  unfold phaseApproxFast phaseApprox
  dsimp only
  rw [phaseTerm_eq_unrolled]

structure Moments7 where
  m0 : Pair
  m1 : Pair
  m2 : Pair
  m3 : Pair
  m4 : Pair
  m5 : Pair
  m6 : Pair
  deriving DecidableEq

def zeroMoments7 : Moments7 :=
  ⟨(0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)⟩

/-- Compute all 7 moments of a zero in a single pass, evaluating `phaseApproxFast` only once. -/
def stepMoments7 (originNum centerNum : Int) (acc : Moments7) (item : Nat × Pair) : Moments7 :=
  let w := item.1
  let amp := item.2
  let base := cmul amp (phaseApproxFast originNum centerNum w)
  let r := residualNum w
  let s : Int := (scale : Int)
  let r1 := r; let s1 := s
  let z1 : Pair := (-base.2, base.1)
  let m1 : Pair := (z1.1 * r1 / s1, z1.2 * r1 / s1)
  let r2 := r1 * r; let s2 := s1 * s
  let z2 : Pair := (-base.1, -base.2)
  let m2 : Pair := (z2.1 * r2 / (s2 * 2), z2.2 * r2 / (s2 * 2))
  let r3 := r2 * r; let s3 := s2 * s
  let z3 : Pair := (base.2, -base.1)
  let m3 : Pair := (z3.1 * r3 / (s3 * 6), z3.2 * r3 / (s3 * 6))
  let r4 := r3 * r; let s4 := s3 * s
  let m4 : Pair := (base.1 * r4 / (s4 * 24), base.2 * r4 / (s4 * 24))
  let r5 := r4 * r; let s5 := s4 * s
  let m5 : Pair := (z1.1 * r5 / (s5 * 120), z1.2 * r5 / (s5 * 120))
  let r6 := r5 * r; let s6 := s5 * s
  let m6 : Pair := (z2.1 * r6 / (s6 * 720), z2.2 * r6 / (s6 * 720))
  ⟨add acc.m0 base, add acc.m1 m1, add acc.m2 m2, add acc.m3 m3,
   add acc.m4 m4, add acc.m5 m5, add acc.m6 m6⟩

def bucketMoments7 (originNum centerNum : Int) (items : List (Nat × Pair)) : Moments7 :=
  items.foldl (stepMoments7 originNum centerNum) zeroMoments7

private theorem stepMoments7_eq (originNum centerNum : Int) (acc : Moments7) (item : Nat × Pair) :
    (stepMoments7 originNum centerNum acc item).m0 = add acc.m0 (moment originNum centerNum item.2 item.1 0) ∧
    (stepMoments7 originNum centerNum acc item).m1 = add acc.m1 (moment originNum centerNum item.2 item.1 1) ∧
    (stepMoments7 originNum centerNum acc item).m2 = add acc.m2 (moment originNum centerNum item.2 item.1 2) ∧
    (stepMoments7 originNum centerNum acc item).m3 = add acc.m3 (moment originNum centerNum item.2 item.1 3) ∧
    (stepMoments7 originNum centerNum acc item).m4 = add acc.m4 (moment originNum centerNum item.2 item.1 4) ∧
    (stepMoments7 originNum centerNum acc item).m5 = add acc.m5 (moment originNum centerNum item.2 item.1 5) ∧
    (stepMoments7 originNum centerNum acc item).m6 = add acc.m6 (moment originNum centerNum item.2 item.1 6) := by
  simp only [stepMoments7, moment, phaseApproxFast_eq, rotate,
    Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
  have hf :
      (factorial 0 : Int) = 1 ∧ (factorial 1 : Int) = 1 ∧ (factorial 2 : Int) = 2 ∧
      (factorial 3 : Int) = 6 ∧ (factorial 4 : Int) = 24 ∧ (factorial 5 : Int) = 120 ∧
      (factorial 6 : Int) = 720 := by decide
  rw [hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2,
    Int.mul_one, int_tdiv_one, int_tdiv_one]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem foldl_moments7_eq (originNum centerNum : Int) (items : List (Nat × Pair)) (acc : Moments7) :
    (items.foldl (stepMoments7 originNum centerNum) acc).m0 =
      items.foldl (fun a x => add a (moment originNum centerNum x.2 x.1 0)) acc.m0 ∧
    (items.foldl (stepMoments7 originNum centerNum) acc).m1 =
      items.foldl (fun a x => add a (moment originNum centerNum x.2 x.1 1)) acc.m1 ∧
    (items.foldl (stepMoments7 originNum centerNum) acc).m2 =
      items.foldl (fun a x => add a (moment originNum centerNum x.2 x.1 2)) acc.m2 ∧
    (items.foldl (stepMoments7 originNum centerNum) acc).m3 =
      items.foldl (fun a x => add a (moment originNum centerNum x.2 x.1 3)) acc.m3 ∧
    (items.foldl (stepMoments7 originNum centerNum) acc).m4 =
      items.foldl (fun a x => add a (moment originNum centerNum x.2 x.1 4)) acc.m4 ∧
    (items.foldl (stepMoments7 originNum centerNum) acc).m5 =
      items.foldl (fun a x => add a (moment originNum centerNum x.2 x.1 5)) acc.m5 ∧
    (items.foldl (stepMoments7 originNum centerNum) acc).m6 =
      items.foldl (fun a x => add a (moment originNum centerNum x.2 x.1 6)) acc.m6 := by
  induction items generalizing acc with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons item rest ih =>
    simp only [List.foldl_cons]
    have hs := stepMoments7_eq originNum centerNum acc item
    have hr := ih (stepMoments7 originNum centerNum acc item)
    rw [hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2.1, hs.2.2.2.2.2.2] at hr
    exact hr

def checkBinFast (originNum centerNum : Int) (m : Nat) (items : List (Nat × Pair)) (ws : List Pair) : Bool :=
  bucketFastGuard originNum centerNum m items &&
  let ms := bucketMoments7 originNum centerNum items
  let tol := scale / 10000000000
  decide (l1Distance ms.m0 (ws.getD 0 (0, 0)) ≤ tol) &&
  decide (l1Distance ms.m1 (ws.getD 1 (0, 0)) ≤ tol) &&
  decide (l1Distance ms.m2 (ws.getD 2 (0, 0)) ≤ tol) &&
  decide (l1Distance ms.m3 (ws.getD 3 (0, 0)) ≤ tol) &&
  decide (l1Distance ms.m4 (ws.getD 4 (0, 0)) ≤ tol) &&
  decide (l1Distance ms.m5 (ws.getD 5 (0, 0)) ≤ tol) &&
  decide (l1Distance ms.m6 (ws.getD 6 (0, 0)) ≤ tol)

theorem checkBinFast_sound {originNum centerNum : Int} {m : Nat} {items : List (Nat × Pair)} {ws : List Pair}
    (h : checkBinFast originNum centerNum m items ws = true) :
    bucketFastGuard originNum centerNum m items = true ∧
    ∀ p < 7, momentGuard originNum centerNum items p (ws.getD p (0, 0)) = true := by
  unfold checkBinFast at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨hbg, h0, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨hbg, fun p hp => ?_⟩
  have hm := foldl_moments7_eq originNum centerNum items zeroMoments7
  unfold momentGuard bucketMoment
  simp only [decide_eq_true_eq]
  have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  unfold bucketMoments7 at h0 h1 h2 h3 h4 h5 h6
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hm.1] at h0; exact h0
  · rw [hm.2.1] at h1; exact h1
  · rw [hm.2.2.1] at h2; exact h2
  · rw [hm.2.2.2.1] at h3; exact h3
  · rw [hm.2.2.2.2.1] at h4; exact h4
  · rw [hm.2.2.2.2.2.1] at h5; exact h5
  · rw [hm.2.2.2.2.2.2] at h6; exact h6

#print axioms phaseApproxFast_eq
#print axioms checkBinFast_sound

abbrev pairBias : Int := 2^70
abbrev pairShift : Nat := 2^71

def unpackPair (z : Nat) : Pair :=
  (((z % pairShift : Nat) : Int) - pairBias, ((z / pairShift : Nat) : Int) - pairBias)

def unpackItems : Nat → List Nat → List (Nat × Pair) × List Nat
  | 0, rest => ([], rest)
  | n + 1, w :: p :: rest =>
    let (xs, rem) := unpackItems n rest
    ((w, unpackPair p) :: xs, rem)
  | _ + 1, rest => ([], rest)

def unpackBinsAux : Nat → List Nat → List (Nat × List (Nat × Pair) × List Pair)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, m :: k :: rest =>
    let (items, afterItems) := unpackItems k rest
    match afterItems with
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: tail =>
      let ws := [unpackPair w0, unpackPair w1, unpackPair w2, unpackPair w3,
                 unpackPair w4, unpackPair w5, unpackPair w6]
      (m, items, ws) :: unpackBinsAux fuel tail
    | _ => []
  | _ + 1, [_] => []

def unpackBins (data : List Nat) : List (Nat × List (Nat × Pair) × List Pair) :=
  unpackBinsAux data.length data

def checkPackedBinsAux (originNum centerNum : Int) : Nat → List Nat → Bool
  | 0, [] => true
  | 0, _ :: _ => false
  | _ + 1, [] => true
  | fuel + 1, m :: k :: rest =>
    let (items, afterItems) := unpackItems k rest
    match afterItems with
    | w0 :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: tail =>
      let ws := [unpackPair w0, unpackPair w1, unpackPair w2, unpackPair w3,
                 unpackPair w4, unpackPair w5, unpackPair w6]
      checkBinFast originNum centerNum m items ws &&
        checkPackedBinsAux originNum centerNum fuel tail
    | _ => false
  | _ + 1, [_] => false

def checkPackedBins (originNum centerNum : Int) (data : List Nat) : Bool :=
  checkPackedBinsAux originNum centerNum data.length data

private theorem checkPackedBinsAux_sound (originNum centerNum : Int) :
    ∀ (fuel : Nat) (data : List Nat),
      checkPackedBinsAux originNum centerNum fuel data = true →
      (unpackBinsAux fuel data).all (fun (m, items, ws) => checkBinFast originNum centerNum m items ws) = true
  | 0, [], _ => rfl
  | 0, _ :: _, h => by simp [checkPackedBinsAux] at h
  | _ + 1, [], _ => rfl
  | _ + 1, [_], h => by simp [checkPackedBinsAux] at h
  | fuel + 1, m :: k :: rest, h => by
    unfold checkPackedBinsAux at h
    unfold unpackBinsAux
    dsimp only at h ⊢
    split at h
    · rename_i w0 w1 w2 w3 w4 w5 w6 tail _
      simp only [List.all_cons, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, checkPackedBinsAux_sound originNum centerNum fuel tail h.2⟩
    · simp at h

theorem checkPackedBins_sound {originNum centerNum : Int} {data : List Nat}
    (h : checkPackedBins originNum centerNum data = true) :
    (unpackBins data).all (fun (m, items, ws) => checkBinFast originNum centerNum m items ws) = true :=
  checkPackedBinsAux_sound originNum centerNum data.length data h

#print axioms checkPackedBins_sound

end MertensFullGrid.LeftCoeff
