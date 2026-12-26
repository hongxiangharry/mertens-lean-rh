import LinearReplay

namespace MertensAdaptive

private def evens {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evens rest

private def odds {α : Type*} : List α → List α
  | [] | [_] => []
  | _ :: b :: rest => b :: odds rest

private theorem evens_getD {α : Type*} (xs : List α) (j : ℕ) (v : α) :
    (evens xs).getD j v = xs.getD (2*j) v := by
  match xs, j with
  | [], _ => simp [evens]
  | [a], 0 => rfl
  | [a], j+1 => simp [evens, Nat.mul_succ]
  | a :: b :: rest, 0 => rfl
  | a :: b :: rest, j+1 =>
      rw [show 2*(j+1) = (2*j+1)+1 by omega]
      simpa only [evens, List.getD_cons_succ] using evens_getD rest j v

private theorem odds_getD {α : Type*} (xs : List α) (j : ℕ) (v : α) :
    (odds xs).getD j v = xs.getD (2*j+1) v := by
  match xs, j with
  | [], _ => simp [odds]
  | [a], _ => simp [odds]
  | a :: b :: rest, 0 => rfl
  | a :: b :: rest, j+1 =>
      rw [show 2*(j+1)+1 = ((2*j+1)+1)+1 by omega]
      simpa only [odds, List.getD_cons_succ] using odds_getD rest j v

/-- Take even and odd entries by a linear list pass at each level,
eliminating a separate indexed lookup at every leaf of the transform. -/
def fftInput (s : ℕ) (twiddle : ℕ → List Fixed) : ℕ → List Fixed → List Fixed
  | 0, input => [input.headD default]
  | d+1, input =>
    let a := fftInput s twiddle d (evens input)
    let b := fftInput s twiddle d (odds input)
    let wb := List.zipWith (Fixed.mul s) (twiddle d) b
    List.zipWith Fixed.add a wb ++ List.zipWith Fixed.sub a wb

theorem fftInput_eq (s : ℕ) (twiddle : ℕ → List Fixed) (d : ℕ)
    (input : List Fixed) :
    fftInput s twiddle d input = fftList s twiddle d (fun j => input.getD j default) := by
  induction d generalizing input with
  | zero => cases input <;> rfl
  | succ d ih =>
    simp only [fftInput, fftList, ih, evens_getD, odds_getD]

def evaluateInput (s d : ℕ) (input : List Fixed) : List Fixed :=
  let powerLists := (twiddles s d).map Array.toList
  fftInput s (fun l => powerLists.getD l []) d input

theorem evaluateInput_eq (s d : ℕ) (input : List Fixed) :
    evaluateInput s d input = (evaluateLinear s d input.toArray).toList := by
  unfold evaluateInput evaluateLinear
  simp [fftInput_eq, List.getD_eq_getElem?_getD]

private def withInt {α : Type*} : Int → (Int → α) → α
  | .ofNat n, k => k (.ofNat n)
  | .negSucc n, k => k (.negSucc n)

private def withFixed {α : Type*} (z : Fixed) (k : Fixed → α) : α :=
  withInt z.re fun a => withInt z.im fun b => k ⟨a,b⟩

@[simp] private theorem withFixed_eq {α : Type*} (z : Fixed) (k : Fixed → α) :
    withFixed z k = k z := by
  rcases z with ⟨a,b⟩
  cases a <;> cases b <;> rfl

/-- Consume each half once. The positive outputs are emitted in order
while the negative outputs are accumulated in reverse order. -/
def butterflyPass (s : ℕ) :
    List Fixed → List Fixed → List Fixed → List Fixed → List Fixed
  | w :: ws, a :: as, b :: bs, negative =>
      withFixed (w.mul s b) fun p =>
        withFixed (a.add p) fun plus =>
          withFixed (a.sub p) fun minus =>
            plus :: butterflyPass s ws as bs (minus :: negative)
  | _, _, _, negative => negative.reverse

private theorem butterflyPass_eq (s : ℕ) (ws as bs negative : List Fixed) :
    butterflyPass s ws as bs negative =
      List.zipWith Fixed.add as (List.zipWith (Fixed.mul s) ws bs) ++
        negative.reverse ++
        List.zipWith Fixed.sub as (List.zipWith (Fixed.mul s) ws bs) := by
  match ws, as, bs with
  | [], _, _ => simp [butterflyPass]
  | _ :: _, [], _ => simp [butterflyPass]
  | _ :: _, _ :: _, [] => simp [butterflyPass]
  | w :: ws, a :: as, b :: bs =>
      rw [butterflyPass]
      simp only [withFixed_eq]
      rw [butterflyPass_eq]
      simp [List.append_assoc]

def fftPass (s : ℕ) (twiddle : ℕ → List Fixed) : ℕ → List Fixed → List Fixed
  | 0, input => [input.headD default]
  | d+1, input =>
      butterflyPass s (twiddle d) (fftPass s twiddle d (evens input))
        (fftPass s twiddle d (odds input)) []

theorem fftPass_eq (s : ℕ) (twiddle : ℕ → List Fixed) (d : ℕ) (input : List Fixed) :
    fftPass s twiddle d input = fftInput s twiddle d input := by
  induction d generalizing input with
  | zero => rfl
  | succ d ih => simp [fftPass, fftInput, ih, butterflyPass_eq]

def evaluatePass (s d : ℕ) (input : List Fixed) : List Fixed :=
  let powerLists := (twiddles s d).map Array.toList
  fftPass s (fun l => powerLists.getD l []) d input

theorem evaluatePass_eq (s d : ℕ) (input : List Fixed) :
    evaluatePass s d input = (evaluateLinear s d input.toArray).toList := by
  rw [← evaluateInput_eq]
  simp [evaluatePass, evaluateInput, fftPass_eq]

#print axioms fftInput_eq
#print axioms evaluateInput_eq
#print axioms evaluatePass_eq

end MertensAdaptive
