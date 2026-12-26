module
public import Conjectures.Goldbach.RHFourWheelMertensLower
import LeftCertified
import MiddleCertified
import Band256

namespace MertensFullGrid.Global

open MertensFullGrid.LeftCert MertensFullGrid.Fast MertensAdaptive.Band256

/-- Global Chebyshev one-sided bound on `(10^12, 118098000000000)` obtained by merging:
1. Left regime `[10^12, 4×10^13]` (`MertensFullGrid.LeftCert.leftCertified`)
2. Middle regime `[4×10^13, 1.04×10^14]` (`MertensFullGrid.Fast.middleCertified`)
3. Right bridge `[103999999999999, 118098000000000]` (`MertensAdaptive.Band256.budget`)
under ordinary `RiemannHypothesis`. -/
public theorem globalChebyshevGap (hRH : RiemannHypothesis) {t : ℝ}
    (ht : (10 : ℝ) ^ 12 < t) (hu : t < 118098000000000) :
    t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * Real.sqrt t := by
  by_cases h1 : t ≤ 40000000000000
  · exact leftCertified hRH ht.le h1
  · by_cases h2 : t ≤ 104000000000000
    · exact middleCertified hRH (le_of_not_ge h1) h2
    · exact MertensAdaptive.Band256.budget hRH (by linarith only [h2]) hu.le

/-- Global Goldbach Mertens strict lower bound for all real `x > 10^12` under ordinary `RiemannHypothesis`. -/
public theorem globalMertensStrictLower (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (10 : ℝ) ^ 12 < x → GoldbachMertensTight.StrictLowerBound x :=
  Conjectures.Goldbach.RHFourWheelMertensLowerFrom hRH
    MertensAdaptive.Band256.fourRoots (L := (10 : ℝ) ^ 12) (le_refl _)
    (fun _ ht hu => globalChebyshevGap hRH ht hu)

/-- Exact frozen-window Goldbach Mertens strict lower bound (`10^12 < x ≤ 10^15`) under ordinary `RiemannHypothesis`. -/
public theorem frozenWindowMertensLower (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (10 : ℝ) ^ 12 < x → x ≤ (10 : ℝ) ^ 15 → GoldbachMertensTight.StrictLowerBound x :=
  fun x hx _ => globalMertensStrictLower hRH x hx

#print axioms globalChebyshevGap
#print axioms globalMertensStrictLower
#print axioms frozenWindowMertensLower

end MertensFullGrid.Global
