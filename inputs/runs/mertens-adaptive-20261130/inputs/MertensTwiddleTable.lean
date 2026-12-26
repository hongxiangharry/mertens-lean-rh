import FixedComplex
import MertensTwiddle

/-! Fixed-point FFT twiddles computed by a linear scan of each stage. -/

namespace MertensAdaptive

open MertensKernel.Phase Complex

def roundFixed (scale : ℕ) (z : ComplexRat) : Fixed :=
  ⟨roundNumerator scale z.re, roundNumerator scale z.im⟩

theorem roundFixed_value (scale : ℕ) (z : ComplexRat) :
    (roundFixed scale z).value scale = (roundComplex scale z).toComplex := by
  apply Complex.ext <;> simp [roundFixed, Fixed.value, roundComplex, roundComponent,
    ComplexRat.toComplex]

def fixedTwiddleSeed (scale : ℕ) : ℕ → Fixed
  | 0 => ⟨-(scale : ℤ), 0⟩
  | 1 => ⟨0, scale⟩
  | n+2 => roundFixed scale (twiddleSeedRat (n+2))

theorem fixedTwiddleSeed_value {scale : ℕ} (hs : 0 < scale) (level : ℕ) :
    (fixedTwiddleSeed scale level).value scale = (twiddleSeed scale level).toComplex := by
  have h : (scale : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rcases level with _ | _ | n
  · apply Complex.ext <;>
      simp [fixedTwiddleSeed, twiddleSeed, Fixed.value, ComplexRat.toComplex, h]
  · apply Complex.ext <;>
      simp [fixedTwiddleSeed, twiddleSeed, Fixed.value, ratComplexI, ComplexRat.toComplex, h]
  · simpa only [fixedTwiddleSeed, twiddleSeed] using
      roundFixed_value scale (twiddleSeedRat (n+2))

def fixedOne (scale : ℕ) : Fixed := ⟨scale, 0⟩

private theorem fixedOne_value {scale : ℕ} (hs : 0 < scale) :
    (fixedOne scale).value scale = 1 := by
  have h : (scale : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  apply Complex.ext <;> simp [fixedOne, Fixed.value, h]

def fixedTwiddleIter (scale : ℕ) (seed : Fixed) : ℕ → Fixed
  | 0 => fixedOne scale
  | j+1 => seed.mul scale (fixedTwiddleIter scale seed j)

def twiddleArray (scale level : ℕ) : Array Fixed :=
  let seed := fixedTwiddleSeed scale level
  ((List.replicate (2^level-1) ()).scanl
    (fun acc _ => seed.mul scale acc) (fixedOne scale)).toArray

@[simp] theorem twiddleArray_size (scale level : ℕ) :
    (twiddleArray scale level).size = 2^level := by
  simpa [twiddleArray] using Nat.sub_add_cancel
    (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := level))

private theorem foldl_twiddle (scale : ℕ) (seed : Fixed) (n : ℕ) :
    (List.replicate n ()).foldl (fun acc _ => seed.mul scale acc) (fixedOne scale) =
      fixedTwiddleIter scale seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ',
      List.foldl_append, ih]
    rfl

theorem twiddleArray_get (scale level j : ℕ) (hj : j < (twiddleArray scale level).size) :
    (twiddleArray scale level)[j] = fixedTwiddleIter scale (fixedTwiddleSeed scale level) j := by
  have hlt : j < 2^level := by simpa using hj
  have hmin : min j (2^level-1) = j := by omega
  simp [twiddleArray, List.take_replicate, hmin, foldl_twiddle]

/-- Each output is enclosed using its own step count and the same two bounds on the scale. -/
theorem twiddleArray_error {scale : ℕ} (hs : 0 < scale) (hcap : scale ≤ 2^60)
    (level j : ℕ) (hj : j < (twiddleArray scale level).size)
    (hsmall : (j : ℝ) * (6 / (scale : ℝ)) ≤ 1) :
    ‖(unitPhase (Real.pi / (2 : ℝ)^level))^j -
      ((twiddleArray scale level)[j]).value scale‖ ≤ (j : ℝ) * (6 / (scale : ℝ)) := by
  let seed := fixedTwiddleSeed scale level
  have hseed : ‖unitPhase (Real.pi / (2 : ℝ)^level) - seed.value scale‖ ≤
      2 / (scale : ℝ) := by
    dsimp [seed]
    rw [fixedTwiddleSeed_value hs]
    exact twiddleSeed_error hs hcap level
  have hround (j : ℕ) : ‖seed.value scale * (fixedTwiddleIter scale seed j).value scale -
      (fixedTwiddleIter scale seed (j+1)).value scale‖ ≤ 2 / (scale : ℝ) :=
    Fixed.value_mul_error hs seed _
  rw [twiddleArray_get]
  have hδ : 2 * (2 / (scale : ℝ)) + 2 / (scale : ℝ) = 6 / (scale : ℝ) := by ring
  rw [← hδ] at hsmall ⊢
  exact unitPowers_error (fun j => (fixedTwiddleIter scale seed j).value scale)
    (norm_unitPhase _) hseed (by positivity) (fixedOne_value hs) hround j hsmall

/-- The same bound at the ordinary array-access interface used by the FFT. -/
theorem twiddleArray_getD_error {scale : ℕ} (hs : 0 < scale) (hcap : scale ≤ 2^60)
    (level j : ℕ) (hj : j < 2^level) (hsmall : (j : ℝ) * (6 / (scale : ℝ)) ≤ 1) :
    ‖(unitPhase (Real.pi / (2 : ℝ)^level))^j -
      ((twiddleArray scale level).getD j default).value scale‖ ≤ (j : ℝ) * (6 / (scale : ℝ)) := by
  have h : j < (twiddleArray scale level).size := by simpa using hj
  rw [← Array.getElem_eq_getD (h := h) default]
  exact twiddleArray_error hs hcap level j h hsmall

#print axioms twiddleArray_error
#print axioms twiddleArray_getD_error

end MertensAdaptive
