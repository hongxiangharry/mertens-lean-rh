import BatchCheck

namespace MertensAdaptive

/-- Sequentially merge the half transforms, without indexing a vector at each
butterfly during kernel reduction. -/
def fftList (s : ℕ) (twiddle : ℕ → List Fixed) : ℕ → (ℕ → Fixed) → List Fixed
  | 0, input => [input 0]
  | d+1, input =>
    let a := fftList s twiddle d (fun i => input (2*i))
    let b := fftList s twiddle d (fun i => input (2*i+1))
    let wb := List.zipWith (Fixed.mul s) (twiddle d) b
    List.zipWith Fixed.add a wb ++ List.zipWith Fixed.sub a wb

private theorem fftList_length (s : ℕ) (twiddle : ℕ → List Fixed)
    (d : ℕ) (input : ℕ → Fixed) (ht : ∀ l < d, (twiddle l).length = 2^l) :
    (fftList s twiddle d input).length = 2^d := by
  induction d generalizing input with
  | zero => simp [fftList]
  | succ d ih =>
    have hl : ∀ l < d, (twiddle l).length = 2^l := fun l h => ht l (by omega)
    simp only [fftList, List.length_append, List.length_zipWith,
      ih _ hl, ht d (by omega), min_self, pow_succ, Nat.mul_two]

theorem fftList_eq (s : ℕ) (twiddle : ℕ → List Fixed) (d : ℕ)
    (input : ℕ → Fixed) (ht : ∀ l < d, (twiddle l).length = 2^l) :
    (fftList s twiddle d input).toArray =
      fft s (fun l j => (twiddle l).getD j default) d input := by
  induction d generalizing input with
  | zero => simp [fftList, fft]
  | succ d ih =>
    let n := 2^d
    let a := fftList s twiddle d (fun i => input (2*i))
    let b := fftList s twiddle d (fun i => input (2*i+1))
    let wb := List.zipWith (Fixed.mul s) (twiddle d) b
    have hl : ∀ l < d, (twiddle l).length = 2^l := fun l h => ht l (by omega)
    have htlen : (twiddle d).length = n := ht d (by omega)
    have halen : a.length = n := fftList_length s twiddle d _ hl
    have hblen : b.length = n := fftList_length s twiddle d _ hl
    have hwlen : wb.length = n := by simp [wb, htlen, hblen]
    have hplus : (List.zipWith Fixed.add a wb).length = n := by simp [halen, hwlen]
    have hminus : (List.zipWith Fixed.sub a wb).length = n := by simp [halen, hwlen]
    have haeq := ih (fun i => input (2*i)) hl
    have hbeq := ih (fun i => input (2*i+1)) hl
    have read (x : List Fixed) (j : ℕ) (hj : j < x.length) :
        x.toArray.getD j default = x[j] := by
      rw [← Array.getElem_eq_getD (h := by simpa using hj) default]
      simp
    apply Array.ext
    · simp [fftList_length s twiddle (d+1) input ht]
    · intro j h1 h2
      have hj : j < 2^(d+1) := by simpa using h2
      rw [Array.getElem_eq_getD (h := h1) default, Array.getElem_eq_getD (h := h2) default]
      change ((List.zipWith Fixed.add a wb ++ List.zipWith Fixed.sub a wb).toArray).getD j default =
        (fft s (fun l k => (twiddle l).getD k default) (d+1) input).getD j default
      have hJ : j < (List.zipWith Fixed.add a wb ++ List.zipWith Fixed.sub a wb).length := by
        rw [List.length_append, hplus, hminus]
        simpa [n, pow_succ, Nat.mul_two] using hj
      rw [read _ j hJ, fft, ofFn_getD _ _ hj]
      by_cases hjn : j < n
      · rw [List.getElem_append_left (by rwa [hplus]), ite_eq_left hjn,
          ← haeq, ← hbeq,
          read a j (by rwa [halen]), read b j (by rwa [hblen]),
          List.getElem_zipWith]
        change a[j].add ((List.zipWith (Fixed.mul s) (twiddle d) b)[j]) =
          a[j].add (Fixed.mul s ((twiddle d).getD j default) b[j])
        rw [List.getElem_zipWith, List.getD_eq_getElem (twiddle d) default (by rwa [htlen])]
      · have hsub : j-n < n := by
          rw [pow_succ, Nat.mul_two] at hj
          omega
        rw [List.getElem_append_right (by simpa [hplus] using le_of_not_gt hjn), ite_eq_right hjn]
        simp only [hplus, List.getElem_zipWith]
        rw [← haeq, ← hbeq, read a (j-n) (by rwa [halen]), read b (j-n) (by rwa [hblen])]
        change a[j-n].sub ((List.zipWith (Fixed.mul s) (twiddle d) b)[j-n]) =
          a[j-n].sub (Fixed.mul s ((twiddle d).getD (j-n) default) b[j-n])
        rw [List.getElem_zipWith, List.getD_eq_getElem (twiddle d) default (by rwa [htlen])]

def evaluateLinear (s d : ℕ) (a : Array Fixed) : Array Fixed :=
  let powerLists := (twiddles s d).map Array.toList
  (fftList s (fun l => powerLists.getD l []) d (fun j => a.getD j default)).toArray

theorem evaluateLinear_eq (s d : ℕ) (a : Array Fixed) :
    evaluateLinear s d a = evaluate s d a := by
  let powerLists := (twiddles s d).map Array.toList
  have hL (l : ℕ) (hl : l < d) : powerLists.getD l [] = (twiddleArray s l).toList := by
    change ((Array.ofFn (n := d) fun l => twiddleArray s l).map Array.toList).getD l [] = _
    simp only [Array.map_ofFn]
    exact ofFn_getD _ _ hl
  have ht (l : ℕ) (hl : l < d) : (powerLists.getD l []).length = 2^l := by
    rw [hL l hl]
    simp
  unfold evaluateLinear evaluate
  rw [fftList_eq _ _ _ _ ht]
  have harray (l : ℕ) (hl : l < d) : (twiddles s d).getD l #[] = twiddleArray s l :=
    ofFn_getD _ _ hl
  have hcongr (n : ℕ) (u v : ℕ → ℕ → Fixed)
      (he : ∀ l < n, ∀ j, u l j = v l j) (f : ℕ → Fixed) :
      fft s u n f = fft s v n f := by
    induction n generalizing f with
    | zero => simp [fft]
    | succ n ih =>
      simp only [fft, ih (fun l hl => he l (by omega)) _]
      congr
      funext i
      simp only [he n (by omega)]
  apply hcongr
  intro l hl j
  rw [hL l hl, harray l hl]
  simp [List.getD_eq_getElem?_getD]

#print axioms fftList_eq
#print axioms evaluateLinear_eq

end MertensAdaptive
