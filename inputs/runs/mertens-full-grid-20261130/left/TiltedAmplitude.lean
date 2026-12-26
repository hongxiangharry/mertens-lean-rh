import TiltedPair
import TiltedTaylor

namespace MertensFullGrid.TiltedKernel

open Complex
open scoped BigOperators

/-- Replace the exponential in the exact damped amplitude by its polynomial.
For rational ordinates this expression uses rational complex arithmetic. -/
noncomputable def amplitudePolynomial (width g : ℝ) (d : ℕ) : ℂ :=
  let z := linePoint g
  let a := (width : ℂ)*z
  24*(a*a-4*a+6-(2*a+6)*(∑ k ∈ Finset.range d, (-a)^k/(k.factorial : ℂ)))/(a^4*z)

theorem amplitude_polynomial_error (width g : ℝ) (d : ℕ) {R : ℝ}
    (hw : width ≠ 0) (hR : 0 ≤ R) (hcap : R < (d+1 : ℝ))
    (ha : ‖(width : ℂ)*linePoint g‖ ≤ R) :
    let z := linePoint g
    let a := (width : ℂ)*z
    ‖pairedValue width 0 g - amplitudePolynomial width g d‖ ≤
      ‖(24 : ℂ)*(2*a+6)/(a^4*z)‖ * ((R^d/(d.factorial : ℝ))/(1-R/(d+1 : ℝ))) := by
  let z := linePoint g
  let a := (width : ℂ)*z
  let P : ℂ := ∑ k ∈ Finset.range d, (-a)^k/(k.factorial : ℂ)
  dsimp only
  have he : pairedValue width 0 g - amplitudePolynomial width g d =
      (24*(2*a+6)/(a^4*z))*(P-Complex.exp (-a)) := by
    rw [pairedValue_zero_closed width g hw]
    unfold amplitudePolynomial
    dsimp [a, z, P]
    simp only [div_eq_mul_inv]
    ring
  rw [he, norm_mul, norm_sub_rev]
  have hb : ‖-a‖ ≤ R := by simpa [a, z] using ha
  exact mul_le_mul_of_nonneg_left (exp_taylor_geometric (-a) d hR hcap hb) (norm_nonneg _)

#print axioms amplitude_polynomial_error

end MertensFullGrid.TiltedKernel
