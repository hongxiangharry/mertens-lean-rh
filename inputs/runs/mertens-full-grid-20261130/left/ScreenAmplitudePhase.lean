module
public import ScreenAmplitude
public import ScreenPhaseDrift

@[expose] public section

namespace MertensFullGrid.TiltedKernel

open Complex

/-- Transfer the zero-phase amplitude polynomial enclosure to a complex
coefficient at an arbitrary log argument, while accounting for ordinate
displacement in the phase. -/
theorem screen_amplitude_phase_polynomial {g h u m : ℝ}
    (hm : 0 < m) (hg : m ≤ g) (hh : m ≤ h)
    (hl : 10 ≤ h) (hu : h ≤ 1200000) :
    ‖pairedValue 0.00000486 u g -
      amplitudePolynomial 0.00000486 h 40 * Complex.exp (((h*u : ℝ) : ℂ)*I)‖ ≤
      2 * |g-h| * ((|u| + 2*((2/5)*0.00000486))/m + 1/m^2) + 1e-17 := by
  have hphase := screen_paired_phase_drift (width := 0.00000486) (by norm_num) hm hg hh u
  have hamp := screen_amplitude_polynomial hl hu
  have hunit : ‖Complex.exp (((h*u : ℝ) : ℂ)*I)‖ = 1 := by
    simp [Complex.norm_exp]
  have hpoly :
      ‖pairedValue 0.00000486 u h -
        amplitudePolynomial 0.00000486 h 40 * Complex.exp (((h*u : ℝ) : ℂ)*I)‖ ≤
      1e-17 := by
    rw [pairedValue_phase, ← sub_mul, norm_mul, hunit, mul_one]
    exact hamp
  calc
    _ ≤ ‖pairedValue 0.00000486 u g - pairedValue 0.00000486 u h‖ +
        ‖pairedValue 0.00000486 u h -
          amplitudePolynomial 0.00000486 h 40 * Complex.exp (((h*u : ℝ) : ℂ)*I)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add hphase hpoly

#print axioms screen_amplitude_phase_polynomial

end MertensFullGrid.TiltedKernel
