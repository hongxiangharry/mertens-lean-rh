import AdaptiveZero2000001
import TiltedAmplitudePilot

namespace MertensFullGrid.TiltedKernel

open MertensZeroReplay

/-- An actual critical-line zero in bracket 2000001 has the certified
rational-polynomial coefficient, up to the displayed absolute error. -/
theorem certified_amplitude_2000001 :
    ∃ g : ℝ, riemannZeta (1 / 2 + Complex.I * g) = 0 ∧
      ‖pairedValue 0.00000486 0 g -
        amplitudePolynomial 0.00000486 1131944.928761575 32‖ ≤ 1.1e-16 := by
  let r : Bracket := ⟨113194492876093, 113194492876222⟩
  have hm : r ∈ AdaptiveZero2000001.rows := by
    unfold AdaptiveZero2000001.rows r
    exact List.mem_cons_self
  obtain ⟨g, ⟨hl, hu⟩, hz⟩ := AdaptiveZero2000001.certified.contains r hm
  refine ⟨g, hz, amplitude_2000001_interval ?_ ?_⟩
  · rw [Bracket.lower_eq] at hl
    norm_num [r] at hl
    linarith only [hl]
  · rw [Bracket.upper_eq] at hu
    norm_num [r] at hu
    linarith only [hu]

#print axioms certified_amplitude_2000001

end MertensFullGrid.TiltedKernel
