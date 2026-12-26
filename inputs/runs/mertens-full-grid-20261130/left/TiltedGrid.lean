import TiltedInterpolation
import TiltedPair

namespace MertensFullGrid.TiltedKernel

open scoped BigOperators

/-- Turn bounds at the neighboring log-grid nodes into a bound on the actual
damped spectrum between them. The amplitude at zero is the coefficient used
in the midpoint grid, before adding the Fourier phase. -/
theorem interpolate_paired {ι : Type*} [Fintype ι] (g : ι → ℝ)
    {width l u r curvature : ℝ}
    (hM : (∑ i, (g i)^2 * ‖pairedValue width 0 (g i)‖) ≤ curvature)
    (hlu : l ≤ u) (hur : u ≤ r) :
    (∑ i, (pairedValue width u (g i)).re) ≤
      max (∑ i, (pairedValue width l (g i)).re) (∑ i, (pairedValue width r (g i)).re) +
        curvature*(r-l)^2/8 := by
  simpa only [signedWave, ← pairedValue_phase] using
    (interpolate_signed_wave (fun i => pairedValue width 0 (g i)) g hM hlu hur)

#print axioms interpolate_paired

end MertensFullGrid.TiltedKernel
