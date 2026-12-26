module
public import CertificateBudget
public import MertensPhaseZeros
@[expose] public section

namespace MertensKernel

open MertensZeroReplay

open Phase (lowerEndpoint upperEndpoint)

/-- Interpret rational log bounds and phase rows using the independently certified zero brackets. -/
theorem scoreFromRows {brackets : List Bracket} (cert : Certificate brackets)
    (cell : Cell) (u radius : ℚ) (rows : Fin brackets.length → Phase.Row)
    (hzl : |logArgument ((cell.lo + cell.shift : ℕ) : ℚ)| < 1)
    (hzr : |logArgument ((cell.hi + cell.shift : ℕ) : ℚ)| < 1)
    (hlo : u - radius ≤ 32.40253586 + logPolynomial (logArgument ((cell.lo + cell.shift : ℕ) : ℚ)) -
      logError (logArgument ((cell.lo + cell.shift : ℕ) : ℚ)))
    (hhi : 32.40253595 + logPolynomial (logArgument ((cell.hi + cell.shift : ℕ) : ℚ)) +
      logError (logArgument ((cell.hi + cell.shift : ℕ) : ℚ)) ≤ u + radius)
    (hchecks : ∀ i, (rows i).Check (lowerEndpoint brackets[i.val]) (upperEndpoint brackets[i.val])
      u cell.exponent)
    (hscore : cell.score ≤ 2 * ((List.ofFn (fun i => (rows i).lower)).sum -
      brackets.length * radius)) : cell.ScoreBound := by
  intro y hl hr
  have hzl' : |logArgument ((cell.lo + cell.shift : ℕ) : ℝ)| < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hzl
    unfold logArgument at h ⊢
    push_cast at h ⊢
    exact h
  have hzr' : |logArgument ((cell.hi + cell.shift : ℕ) : ℝ)| < 1 := by
    have h := (Rat.cast_lt (K := ℝ)).2 hzr
    unfold logArgument at h ⊢
    push_cast at h ⊢
    exact h
  have hlo' : (u : ℝ) - (radius : ℝ) ≤ 32.40253586 +
      logPolynomial (logArgument ((cell.lo + cell.shift : ℕ) : ℝ)) -
      logError (logArgument ((cell.lo + cell.shift : ℕ) : ℝ)) := by
    have h := (Rat.cast_le (K := ℝ)).2 hlo
    unfold logPolynomial logError logArgument at h ⊢
    push_cast at h
    norm_num at h ⊢
    exact h
  have hhi' : 32.40253595 + logPolynomial (logArgument ((cell.hi + cell.shift : ℕ) : ℝ)) +
      logError (logArgument ((cell.hi + cell.shift : ℕ) : ℝ)) ≤
      (u : ℝ) + (radius : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hhi
    unfold logPolynomial logError logArgument at h ⊢
    push_cast at h
    norm_num at h ⊢
    exact h
  have habs := logAbs hzl' hzr' hl hr hlo' hhi'
  obtain ⟨F, hF⟩ := Phase.bracketScore_lower cert rows hchecks habs
  refine ⟨F, ?_⟩
  have hsum : (cell.score : ℝ) ≤
      2 * ((∑ i, ((rows i).lower : ℝ)) - (brackets.length : ℝ) * (radius : ℝ)) := by
    rw [List.sum_ofFn] at hscore
    exact_mod_cast hscore
  push_cast at hF
  exact hsum.trans hF

#print axioms MertensKernel.scoreFromRows

end MertensKernel
