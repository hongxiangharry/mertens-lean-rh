import AdaptiveZeros2000017
import HighAmplitude

namespace MertensFullGrid.TiltedKernel

open MertensZeroReplay

set_option maxRecDepth 100000 in
/-- Each of the 1,000 actual zero brackets has a rational midpoint
polynomial that encloses the damped coefficient of a zero in that bracket. -/
theorem high_amplitude_batch :
    ∀ r ∈ AdaptiveZeros2000017.rows, ∃ g ∈ Set.Ioo r.lower r.upper,
      riemannZeta (1 / 2 + Complex.I * g) = 0 ∧
      ‖pairedValue 0.00000486 0 g -
        amplitudePolynomial 0.00000486 ((r.lower + r.upper)/2) 32‖ ≤ 3e-16 := by
  have hb : AdaptiveZeros2000017.rows.all (fun r =>
      decide (110000000000000 ≤ r.lo ∧ r.hi ≤ 120000000000000 ∧ r.hi - r.lo ≤ 2200)) =
      true := by decide +kernel
  intro r hr
  obtain ⟨ha, hz, hw⟩ := of_decide_eq_true (List.all_eq_true.mp hb r hr)
  obtain ⟨g, ⟨hlo, hhi⟩, zero⟩ := AdaptiveZeros2000017.certified.contains r hr
  have hpos : (1100000 : ℝ) ≤ r.lower := by
    rw [Bracket.lower_eq]
    have h : (110000000000000 : ℝ) ≤ r.lo := by exact_mod_cast ha
    linarith
  have hup : r.upper ≤ (1200000 : ℝ) := by
    rw [Bracket.upper_eq]
    have h : (r.hi : ℝ) ≤ 120000000000000 := by exact_mod_cast hz
    linarith
  have hwidth : r.upper - r.lower ≤ 0.000022 := by
    rw [Bracket.lower_eq, Bracket.upper_eq]
    have hn : r.hi ≤ r.lo + 2200 := by omega
    have h : (r.hi : ℝ) ≤ (r.lo : ℝ) + 2200 := by exact_mod_cast hn
    linarith
  refine ⟨g, ⟨hlo, hhi⟩, zero, high_amplitude_near (hpos.trans hlo.le) ?_ ?_ ?_⟩
  · linarith only [hpos, hlo, hhi]
  · linarith only [hup, hlo, hhi]
  · exact abs_le.mpr ⟨by linarith only [hlo, hwidth], by linarith only [hhi, hwidth]⟩

#print axioms high_amplitude_batch

end MertensFullGrid.TiltedKernel
