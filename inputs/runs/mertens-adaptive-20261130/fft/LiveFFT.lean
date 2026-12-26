import SpectralGrid
import BatchCheck
import MertensInputPilotLiterals

namespace MertensAdaptive.LiveFFT

open MertensKernel.Phase MertensAdaptive.Input
open scoped BigOperators

private abbrev radius : ℚ := 1/1000000
private abbrev levels : ℕ := 7
private abbrev scale : ℕ := Pilot.scale

def input (p : ℕ) : Array Fixed :=
  if hp : p < 7 then Pilot.literalInput ⟨p, hp⟩ else #[]

def output (p : ℕ) : Array Fixed := evaluate scale levels (input p)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem input_checks (p : Fin 7) : within (scale/2) (input p) = true := by
  exact (show ∀ p : Fin 7, within (scale/2) (input p) = true from by decide +kernel) p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem radius_checks (p : Fin 7) :
    ∑ q ∈ Finset.range Pilot.length, Pilot.literalError p q ≤ radius := by
  rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
  exact (show ∀ p : Fin 7,
    (List.ofFn (n := Pilot.length) (fun q => Pilot.literalError p q)).sum ≤ radius from by decide +kernel) p

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Replay all seven actual integer transforms and check every output bin. -/
theorem output_checks : ∀ p : Fin 7, within (scale/1000) (output p) = true := by
  decide +kernel

#print axioms output_checks

private noncomputable def fftRadius : ℝ :=
  (radius : ℝ) + MertensAdaptive.error scale 0 (tableError scale levels)
    (((scale/2 : ℕ) : ℝ)/scale) levels

set_option maxRecDepth 20000 in
/-- Every transform output encloses the transform of the true bucket moments
of the certified ordinates. -/
theorem actual_moment_error {p j : ℕ} (hp : p < 7) (hj : j < 2^levels) :
    ‖radixDFT (2^levels) (root levels) (Pilot.exactMoment p) j -
      ((output p).getD j default).value scale‖ ≤ fftRadius := by
  have hinput (q : ℕ) (hq : q < 2^levels) :
      (input p).getD q default = Pilot.center p q := by
    rw [input, dite_eq_left hp]
    unfold Pilot.literalInput
    rw [ofFn_getD _ _ hq]
    exact (Pilot.literalCenter_eq ⟨p,hp⟩ q).symm
  have h := evaluate_mass_error (s := scale) (d := levels) (by decide) (by decide) (by decide) (input p)
    (by simp [input, hp, Pilot.literalInput, Pilot.length, levels]) (input_checks ⟨p,hp⟩)
    (Pilot.exactMoment p) (fun q => (Pilot.literalError ⟨p,hp⟩ q : ℝ))
    (fun q hq => by
      rw [hinput q hq]
      exact (Pilot.moment_error p q).trans
        ((Rat.cast_le (K := ℝ)).2 (Pilot.literalError_le ⟨p,hp⟩ q))) hj
  have hcast := (Rat.cast_le (K := ℝ)).2 (radius_checks ⟨p,hp⟩)
  push_cast at hcast
  have hb : (∑ q ∈ Finset.range (2^levels), (Pilot.literalError ⟨p,hp⟩ q : ℝ)) ≤
      (radius : ℝ) := by
    rw [show 2^levels = Pilot.length by decide]
    norm_num [radius]
    exact hcast
  exact h.trans (add_le_add hb le_rfl)

private def bin (i : Fin Pilot.count) : ℕ := (Pilot.row i).bin
private noncomputable def weight (i : Fin Pilot.count) : ℝ := 1/Pilot.ordinate i

/-- Live, kernel-replayed sine wave at 33 grid points from eight certified
critical-line zeros. The displayed bound uses the seven computed FFT arrays. -/
theorem auditedWave (j : ℕ) (hj : j ≤ 32) :
    (∀ i, riemannZeta (1/2 + Complex.I * Pilot.ordinate i) = 0) ∧
    (∑ i, weight i * Real.sin (Pilot.ordinate i*(32+gridOffset levels j))) ≤
      (∑ p ∈ Finset.range 7, (gridOffset levels j : ℂ)^p *
        ((output p).getD j default).value scale).im +
      (∑ p ∈ Finset.range 7, |gridOffset levels j|^p * fftRadius) +
      (∑ i, |weight i|) * taylorAllowance 7 (4/5) := by
  refine ⟨Pilot.ordinate_zero, ?_⟩
  apply grid_sine_upper levels j 7 Pilot.ordinate weight bin 32
    (fun p => ((output p).getD j default).value scale) (fun _ => fftRadius)
    (by decide) (by norm_num)
  · intro i
    have hV₁ : 0 ≤ gridOffset levels j := by unfold gridOffset; positivity
    have hV₂ : gridOffset levels j ≤ 1/2 := by
      have h : (j : ℝ) ≤ 32 := by exact_mod_cast hj
      norm_num [gridOffset, levels]
      linarith only [h]
    rw [abs_mul, abs_of_nonneg hV₁]
    have h := mul_le_mul (Pilot.residual_le i) hV₂ hV₁ (by norm_num : (0 : ℝ) ≤ 8/5)
    norm_num at h ⊢
    simpa only [bin] using h
  · intro p hp
    have hj' : j < 2^levels := by norm_num [levels]; omega
    exact actual_moment_error hp hj'

#print axioms actual_moment_error
#print axioms auditedWave

end MertensAdaptive.LiveFFT
