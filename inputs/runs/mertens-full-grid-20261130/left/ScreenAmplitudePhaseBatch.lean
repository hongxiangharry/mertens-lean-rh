module
public import ScreenAmplitudePhase
public import AdaptiveZeros1119233

@[expose] public section

namespace MertensFullGrid.TiltedKernel

open MertensZeroReplay

set_option maxRecDepth 40000 in
set_option maxHeartbeats 5000000 in
/-- Apply the phase-amplitude enclosure to every actual zero in one audited
8,192-root batch. The bound is uniform in the log argument. -/
theorem screen_amplitude_phase_batch_1119233
    (i : Fin AdaptiveZeros1119233.rows.length) (u : ℝ) :
    let r := AdaptiveZeros1119233.rows[i]
    let g := AdaptiveZeros1119233.certified.ordinate i
    let h := (r.lower+r.upper)/2
    ‖pairedValue 0.00000486 u g -
      amplitudePolynomial 0.00000486 h 40 * Complex.exp (((h*u : ℝ) : ℂ)*Complex.I)‖ ≤
      2 * |g-h| * ((|u|+2*((2/5)*0.00000486))/r.lower+1/r.lower^2) + 1e-17 := by
  let r := AdaptiveZeros1119233.rows[i]
  let g := AdaptiveZeros1119233.certified.ordinate i
  let h := (r.lower+r.upper)/2
  have checked : AdaptiveZeros1119233.rows.all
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
  have hroot := AdaptiveZeros1119233.certified.ordinate_mem i
  have hrange : r.lower < r.upper := lt_trans hroot.1 hroot.2
  have hmidlo : r.lower ≤ h := by dsimp [h]; linarith
  have hmidhi : h ≤ r.upper := by dsimp [h]; linarith
  have hmidlower : (10 : ℝ) ≤ h := hlow.trans hmidlo
  have hmidupper : h ≤ 1200000 := hmidhi.trans hupp
  exact screen_amplitude_phase_polynomial
    (m := r.lower) (by linarith) hroot.1.le hmidlo hmidlower hmidupper

#print axioms screen_amplitude_phase_batch_1119233

end MertensFullGrid.TiltedKernel
