import FixedComplex

namespace MertensAdaptive

open MertensKernel.Phase

/-- Array-based decimation in time. Each recursive call computes the entire
half-transform before the parent combines them. -/
def fft (s : ℕ) (twiddle : ℕ → ℕ → Fixed) : ℕ → (ℕ → Fixed) → Array Fixed
  | 0, input => #[input 0]
  | d+1, input =>
    let n := 2^d
    let even := fft s twiddle d (fun i => input (2*i))
    let odd := fft s twiddle d (fun i => input (2*i+1))
    Array.ofFn (n := 2^(d+1)) fun i =>
      if i.val < n then
        (even.getD i default).add ((twiddle d i).mul s (odd.getD i default))
      else
        let j := i.val - n
        (even.getD j default).sub ((twiddle d j).mul s (odd.getD j default))

noncomputable def root (d : ℕ) : ℂ := unitPhase (2 * Real.pi / (2 : ℝ)^d)

@[simp] theorem root_norm (d : ℕ) : ‖root d‖ = 1 := norm_unitPhase _

theorem root_squared (d : ℕ) : root (d+1)^2 = root d := by
  rw [pow_two, root, ← unitPhase_add]
  unfold root
  congr 1
  rw [pow_succ]
  ring

theorem root_half (d : ℕ) : root (d+1)^(2^d : ℕ) = -1 := by
  have h : root (d+1) = unitPhase (Real.pi / ((2^d : ℕ) : ℝ)) := by
    unfold root
    congr 1
    push_cast
    rw [pow_succ]
    ring
  rw [h]
  exact unitPhase_half_period (by positivity)

private theorem dft_norm {n j : ℕ} {f : ℕ → ℂ} {M : ℝ} {w : ℂ}
    (hw : ‖w‖ = 1) (hf : ∀ i < n, ‖f i‖ ≤ M) :
    ‖radixDFT n w f j‖ ≤ (n : ℝ) * M := by
  unfold radixDFT
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ ∈ Finset.range n, M := Finset.sum_le_sum (fun i hi => by
      simpa [norm_mul, norm_pow, hw] using hf i (Finset.mem_range.mp hi))
    _ = _ := by simp [nsmul_eq_mul]

/-- Uniform propagated error for a transform of length `2^d`. M bounds the
norm of each exact input, and tw bounds the norm error of every twiddle. -/
noncomputable def error (s : ℕ) (inputError tw M : ℝ) : ℕ → ℝ
  | 0 => inputError
  | d+1 =>
    let e := error s inputError tw M d
    e + e + tw * ((2 : ℝ)^d * M + e) + 2 / (s : ℝ)

theorem ofFn_getD {α : Type*} {n i : ℕ} (f : Fin n → α) (x : α) (hi : i < n) :
    (Array.ofFn f).getD i x = f ⟨i, hi⟩ := by
  have h : i < (Array.ofFn f).size := by simpa using hi
  rw [← Array.getElem_eq_getD (h := h) x]
  simp

@[simp] theorem fft_size (s : ℕ) (tw : ℕ → ℕ → Fixed) (d : ℕ) (f : ℕ → Fixed) :
    (fft s tw d f).size = 2^d := by
  cases d <;> simp [fft]

private theorem butterfly {s : ℕ} (hs : 0 < s) (A B W : Fixed)
    {a b w : ℂ} {e tw M : ℝ} (hw : ‖w‖ = 1)
    (ha : ‖a - A.value s‖ ≤ e) (hb : ‖b - B.value s‖ ≤ e)
    (hW : ‖w - W.value s‖ ≤ tw) (hB : ‖b‖ ≤ M) :
    ‖a + w*b - (A.add (W.mul s B)).value s‖ ≤ e + e + tw * (M+e) + 2 / (s : ℝ) ∧
    ‖a - w*b - (A.sub (W.mul s B)).value s‖ ≤ e + e + tw * (M+e) + 2 / (s : ℝ) := by
  have ht : 0 ≤ tw := (norm_nonneg _).trans hW
  have hB' : ‖B.value s‖ ≤ M + e := by
    have hh := norm_add_le b (B.value s - b)
    rw [show b + (B.value s - b) = B.value s by ring, norm_sub_rev] at hh
    linarith only [hh, hB, hb]
  have hrounded := Fixed.value_mul_error hs W B
  have hplus : ‖(A.value s + W.value s * B.value s) -
      (A.add (W.mul s B)).value s‖ ≤ 2 / (s : ℝ) := by
    rw [Fixed.value_add, show (A.value s + W.value s * B.value s) -
      (A.value s + (W.mul s B).value s) = W.value s * B.value s - (W.mul s B).value s by ring]
    exact hrounded
  have hminus : ‖(A.value s - W.value s * B.value s) -
      (A.sub (W.mul s B)).value s‖ ≤ 2 / (s : ℝ) := by
    rw [Fixed.value_sub, show (A.value s - W.value s * B.value s) -
      (A.value s - (W.mul s B).value s) = (W.mul s B).value s - W.value s * B.value s by ring,
      norm_sub_rev]
    exact hrounded
  obtain ⟨hp, hm⟩ := butterfly_error hw ha hb hW hplus hminus
  have herr := mul_le_mul_of_nonneg_left hB' ht
  constructor <;> linarith only [hp, hm, herr]

/-- Kernel-checked error bound for all outputs of the integer radix-two implementation. -/
theorem fft_error {s : ℕ} (hs : 0 < s) (twiddle : ℕ → ℕ → Fixed)
    (d : ℕ) (f : ℕ → ℂ) (input : ℕ → Fixed) {ei et M : ℝ}
    (hTw : ∀ l < d, ∀ j < 2^l, ‖root (l+1)^j - (twiddle l j).value s‖ ≤ et)
    (hin : ∀ j < 2^d, ‖f j - (input j).value s‖ ≤ ei)
    (hM : ∀ j < 2^d, ‖f j‖ ≤ M) :
    ∀ j < 2^d, ‖radixDFT (2^d) (root d) f j -
      ((fft s twiddle d input).getD j default).value s‖ ≤ error s ei et M d := by
  induction d generalizing f input with
  | zero =>
    intro j hj
    have hj0 : j = 0 := by simpa using hj
    subst j
    simpa [fft, radixDFT, error] using hin 0 (by simp)
  | succ d ih =>
    let n : ℕ := 2^d
    have hN : 2^(d+1) = 2*n := by simp [n, pow_succ, Nat.mul_comm]
    let A := fft s twiddle d (fun i => input (2*i))
    let B := fft s twiddle d (fun i => input (2*i+1))
    let fa := fun i => f (2*i)
    let fb := fun i => f (2*i+1)
    have haPos (i : ℕ) (hi : i < n) : 2*i < 2^(d+1) := by omega
    have hbPos (i : ℕ) (hi : i < n) : 2*i+1 < 2^(d+1) := by omega
    have h_old (l : ℕ) (hl : l < d) := hTw l (by omega)
    have hA (j : ℕ) (hj : j < n) :
        ‖radixDFT n (root d) fa j - (A.getD j default).value s‖ ≤ error s ei et M d :=
      ih fa (fun i => input (2*i)) h_old (fun i hi => hin _ (haPos i hi))
        (fun i hi => hM _ (haPos i hi)) j hj
    have hB (j : ℕ) (hj : j < n) :
        ‖radixDFT n (root d) fb j - (B.getD j default).value s‖ ≤ error s ei et M d :=
      ih fb (fun i => input (2*i+1)) h_old (fun i hi => hin _ (hbPos i hi))
        (fun i hi => hM _ (hbPos i hi)) j hj
    have hc (j : ℕ) (hj : j < n) := butterfly hs (A.getD j default) (B.getD j default) (twiddle d j)
      (show ‖root (d+1)^j‖ = 1 by rw [norm_pow, root_norm, one_pow])
      (hA j hj) (hB j hj) (hTw d (by omega) j hj)
      (dft_norm (root_norm d) (fun i hi => hM _ (hbPos i hi)))
    have hexact (j : ℕ) :
        radixDFT (2*n) (root (d+1)) f j = radixDFT n (root d) fa j +
          root (d+1)^j * radixDFT n (root d) fb j ∧
        radixDFT (2*n) (root (d+1)) f (j+n) = radixDFT n (root d) fa j -
          root (d+1)^j * radixDFT n (root d) fb j := by
      simpa only [root_squared] using radixDFT_butterfly n j (root (d+1)) f (root_half d)
    intro j hj
    rw [fft, ofFn_getD _ _ hj]
    by_cases hj' : j < n
    · rw [ite_eq_left hj']
      change ‖radixDFT (2^(d+1)) (root (d+1)) f j -
        ((A.getD j default).add ((twiddle d j).mul s (B.getD j default))).value s‖ ≤ _
      rw [hN, (hexact j).1]
      simpa only [error, Nat.cast_pow, Nat.cast_ofNat, n] using (hc j hj').1
    · have hn : j-n < n := by omega
      have he : j-n+n = j := by omega
      rw [ite_eq_right hj']
      change ‖radixDFT (2^(d+1)) (root (d+1)) f j -
        ((A.getD (j-n) default).sub ((twiddle d (j-n)).mul s (B.getD (j-n) default))).value s‖ ≤ _
      rw [hN, show radixDFT (2*n) (root (d+1)) f j =
        radixDFT n (root d) fa (j-n) - root (d+1)^(j-n) * radixDFT n (root d) fb (j-n) by
        simpa only [he] using (hexact (j-n)).2]
      simpa only [error, Nat.cast_pow, Nat.cast_ofNat, n] using (hc (j-n) hn).2

#print axioms fft_error

end MertensAdaptive
