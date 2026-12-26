import HornerGrid

namespace MertensFullGrid

open Complex MertensAdaptive MertensKernel.Phase
open scoped BigOperators

/-- A DFT with a unit root cannot amplify the sum of the input radii. -/
theorem dft_le_input_mass (f g : ℕ → ℂ) (j : ℕ) :
    ‖radixDFT gridSize (root 18) f j - radixDFT gridSize (root 18) g j‖ ≤
      ∑ k ∈ Finset.range gridSize, ‖f k-g k‖ := by
  unfold radixDFT
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro k _
  rw [← sub_mul, norm_mul, norm_pow, root_norm, one_pow, mul_one]

/-- The checker can spend a uniform allowance of 0.0361 on inexact inputs
and 0.001 on the two passes including the link to the Horner records. -/
def transformOfChecked {n : ℕ} (γ : Fin n → ℝ) (bins : Fin n → ℕ)
    (fixed : ℕ → ℕ → ℂ) (centers : ℕ → ℕ → ℂ)
    (hres : ∀ i, |γ i-(bins i : ℝ)*Real.pi| ≤ 1.571)
    (hingress : ∀ p < 7,
      (∑ k ∈ Finset.range gridSize,
        ‖bucketMoment 18 bins (shiftedMoment γ (fun i => 2/γ i) gridOrigin (1/2) bins p) k -
          fixed p k‖) ≤ 0.0361)
    (hfft : ∀ j < gridCells, ∀ p < 7,
      ‖radixDFT gridSize (root 18) (fixed p) j-centers j p‖ ≤ 0.001)
    (hcenters : ∀ j (hj : j < gridCells) p, p < 7 →
      (centers j p).im = (signedField (checkedGridCell j hj).word p : ℝ)/fixedScale) :
    TransformBounds γ bins checkedGridCell where
  residual := hres
  centers := centers
  errors := fun _ => 0.038
  errors_nonneg := by intros; norm_num
  weighted_error := by norm_num [Finset.sum_range_succ]
  encloses j hj p hp := by
    let f := bucketMoment 18 bins (shiftedMoment γ (fun i => 2/γ i) gridOrigin (1/2) bins p)
    have h₁ := (dft_le_input_mass f (fixed p) j).trans (hingress p hp)
    have h₂ := hfft j hj p hp
    have h := norm_add_le (radixDFT gridSize (root 18) f j -
        radixDFT gridSize (root 18) (fixed p) j)
      (radixDFT gridSize (root 18) (fixed p) j-centers j p)
    rw [sub_add_sub_cancel] at h
    exact h.trans (by linarith only [h₁, h₂])
  imag_eq := hcenters

/-- Apply the checked grid once the zero brackets and both passes of the
transform are connected to its input and output vectors. -/
theorem middleBandOfChecked {n : ℕ} {γ τ : Fin n → ℝ} {bins : Fin n → ℕ}
    (hRH : RiemannHypothesis) (B : MidpointBounds γ τ)
    (fixed centers : ℕ → ℕ → ℂ)
    (hres : ∀ i, |γ i-(bins i : ℝ)*Real.pi| ≤ 1.571)
    (hingress : ∀ p < 7,
      (∑ k ∈ Finset.range gridSize,
        ‖bucketMoment 18 bins (shiftedMoment γ (fun i => 2/γ i) gridOrigin (1/2) bins p) k -
          fixed p k‖) ≤ 0.0361)
    (hfft : ∀ j < gridCells, ∀ p < 7,
      ‖radixDFT gridSize (root 18) (fixed p) j-centers j p‖ ≤ 0.001)
    (hcenters : ∀ j (hj : j < gridCells) p, p < 7 →
      (centers j p).im = (signedField (checkedGridCell j hj).word p : ℝ)/fixedScale)
    {x : ℝ} (hx : 40000000000000 ≤ x) (hu : x ≤ 104000000000000) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*√x :=
  middleBand hRH B checkedGridCell
    (transformOfChecked γ bins fixed centers hres hingress hfft hcenters) hx hu

#print axioms dft_le_input_mass
#print axioms transformOfChecked
#print axioms middleBandOfChecked

end MertensFullGrid
