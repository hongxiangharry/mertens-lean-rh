import MiddleTransform
import FastFFTMaster
import CoeffIngress
import FFTZeroIngress
import FullMidpointBudget
import FFTInput0
import FFTInput1
import FFTInput2
import FFTInput3
import FFTInput4
import FFTInput5
import FFTInput6

namespace MertensFullGrid.Fast

open MertensAdaptive MertensZeroReplay
open scoped BigOperators

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

abbrev records := Coefficients.chunks.flatten
abbrev rows := MertensFullAdaptiveZeros.rows

theorem word_count : (Coeff.words records).length = rows.length := by
  have h := congrArg List.length ZeroIngress.midpointCodes_eq
  simpa only [Coefficients.midpointCodes, ZeroIngress.zeroCodes, Coeff.words, List.length_map] using h

private def wordIndex : Fin (Coeff.words records).length ≃ Fin rows.length :=
  finCongr word_count

noncomputable def γ (i : Fin (Coeff.words records).length) : ℝ :=
  Coeff.gamma (Coeff.words records)[i]

def carrier (i : Fin (Coeff.words records).length) : ℕ :=
  Coeff.bin (Coeff.words records)[i]

private theorem finCongr_val {n m : ℕ} (h : n = m) (i : Fin n) :
    (finCongr h i).val = i.val := by
  subst m
  rfl

private theorem midpoint_eq (i : Fin (Coeff.words records).length) :
    γ i = BracketError.midpoint rows[wordIndex i] := by
  have h := congrArg (fun l : List ℕ => if hi : i.val < l.length then l[i.val] else 0)
    ZeroIngress.midpointCodes_eq
  change (if hi : i.val < ((Coeff.words records).map Coeff.gammaCode).length
      then ((Coeff.words records).map Coeff.gammaCode)[i.val] else 0) =
    (if hj : i.val < (midpointCodes rows).length then (midpointCodes rows)[i.val] else 0) at h
  have hi : i.val < ((Coeff.words records).map Coeff.gammaCode).length := by simp
  have hj : i.val < (midpointCodes rows).length := by
    simpa only [midpointCodes_length, ← word_count] using i.isLt
  simp only [dite_eq_left hi, dite_eq_left hj, List.getElem_map] at h
  have hval : (wordIndex i).val = i.val :=
    finCongr_val word_count i
  rw [γ, Coeff.gamma, midpoint_eq_code]
  simp only [Fin.getElem_fin, hval]
  rw [h]
  have hd : (Coeff.denominator : ℝ) = 2 * bracketScale := by
    norm_num [Coeff.denominator, bracketScale]
  rw [hd]

private theorem midpointBounds_finCongr {n m : ℕ} (h : n = m)
    {μ τ : Fin m → ℝ} (B : MidpointBounds μ τ) :
    MidpointBounds (μ ∘ finCongr h) (τ ∘ finCongr h) := by
  subst m
  exact B

private theorem midpointBudget : MidpointBounds γ
    (fun i => MertensFullAdaptiveZeros.certified.ordinate (wordIndex i)) := by
  let τ := MertensFullAdaptiveZeros.certified.ordinate
  let μ (i : Fin rows.length) := BracketError.midpoint rows[i]
  have B : MidpointBounds μ τ := FullMidpointBudget.midpointBounds
  have hg : γ = μ ∘ wordIndex := funext midpoint_eq
  rw [hg]
  exact midpointBounds_finCongr word_count B

private theorem column_center {p x : ℕ} (hp : p < 7) (hx : x < 512) (y : ℕ) :
    (decode ((FFTMatrix.columns p).getD x default).input).getD y (0,0) =
      ((records.getD (x+512*y) ([],[])).2.getD p (0,0)) := by
  have h : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact FFTInput0.coeff_eq hx y
  · exact FFTInput1.coeff_eq hx y
  · exact FFTInput2.coeff_eq hx y
  · exact FFTInput3.coeff_eq hx y
  · exact FFTInput4.coeff_eq hx y
  · exact FFTInput5.coeff_eq hx y
  · exact FFTInput6.coeff_eq hx y

private theorem input_center {p : ℕ} (hp : p < 7) (k : ℕ) :
    (input p k).value (2^60) = Coeff.centerAt records p k := by
  have hx : k%512 < 512 := Nat.mod_lt _ (by decide)
  have hk : k%512 + 512*(k/512) = k := Nat.mod_add_div k 512
  unfold input fixedInput
  rw [column_center hp hx (k/512), hk]
  rfl

/-- The fully joined middle interval with ordinary RH as its sole hypothesis. -/
theorem middleCertified (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 40000000000000 ≤ x) (hu : x ≤ 104000000000000) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*Real.sqrt x := by
  apply middleBandOfChecked (bins := carrier) hRH midpointBudget
    (fun p j => (input p j).value (2^60)) (fun j p => (output p j).value (2^60))
  · exact Coeff.word_residual Coefficients.tags
  · intro p hp
    simp_rw [input_center hp]
    exact Coeff.analyticIngress Coefficients.size (word_count.trans MertensFullAdaptiveZeros.rows_length)
      Coefficients.tags Coefficients.moments hp
  · intro j hj p hp
    exact (numeric_enclosure hp hj).trans (by simpa only [show (1 / 1000 : ℝ) = 1e-3 by norm_num]
      using transformError_small)
  · intro j hj p hp
    simpa only [fixedScale, Nat.cast_pow, Nat.cast_ofNat] using output_matches_horner hp hj
  · exact hx
  · exact hu

#print axioms middleCertified

end MertensFullGrid.Fast
