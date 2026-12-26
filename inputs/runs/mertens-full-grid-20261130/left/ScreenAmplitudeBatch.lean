import ScreenAmplitude
import AdaptiveZeros070657

namespace MertensFullGrid.TiltedKernel

open MertensZeroReplay

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
/-- The analytic error radius applies to all selected zeros in the 8,192-row
batch, with the endpoint inequalities checked on the actual Lean list. -/
theorem screen_amplitude_batch_070657 (i : Fin AdaptiveZeros070657.rows.length) :
    let r := AdaptiveZeros070657.rows[i]
    ‖pairedValue 0.00000486 0 (AdaptiveZeros070657.certified.ordinate i) -
      amplitudePolynomial 0.00000486 ((r.lower+r.upper)/2) 40‖ ≤
      bracketAmplitudeRadius r := by
  let r := AdaptiveZeros070657.rows[i]
  have checked : AdaptiveZeros070657.rows.all
      (fun r => decide (1000000000 ≤ r.lo ∧ r.hi ≤ 120000000000000)) = true := by
    decide +kernel
  obtain ⟨hl, hu⟩ := of_decide_eq_true
    (List.all_eq_true.mp checked r (List.getElem_mem i.isLt))
  have hlow : (10 : ℝ) ≤ r.lower := by
    rw [Bracket.lower_eq]
    have h : (1000000000 : ℝ) ≤ r.lo := by exact_mod_cast hl
    linarith only [h]
  have hupp : r.upper ≤ (1200000 : ℝ) := by
    rw [Bracket.upper_eq]
    have h : (r.hi : ℝ) ≤ 120000000000000 := by exact_mod_cast hu
    linarith only [h]
  exact screen_amplitude_from_certified AdaptiveZeros070657.certified i hlow hupp

#print axioms screen_amplitude_batch_070657

end MertensFullGrid.TiltedKernel
