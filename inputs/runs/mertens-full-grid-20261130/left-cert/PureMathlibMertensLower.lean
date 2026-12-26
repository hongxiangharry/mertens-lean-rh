module
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Chebyshev
import GlobalMertensLower

/-!
# Pure-Mathlib Public Interface for the Global Goldbach–Mertens Lower Bound

This module eliminates ALL non-Mathlib `public import`s and ALL custom definitions
from the public theorem statements:
- Public imports: strictly 3 Mathlib 4.36 modules (`RiemannZeta`, `EulerMascheroni`, `Chebyshev`).
- Theorem statements: 100% pure Mathlib 4.36 primitives + standard `RiemannHypothesis`.
- Kernel axioms: strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace MertensFullGrid.PureMathlib

/-- Global Goldbach–Mertens strict lower bound for all real `x > 10^12` under ordinary
`RiemannHypothesis`, stated exclusively in pure Mathlib 4.36 primitives. -/
public theorem globalMertensStrictLower (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (10 : ℝ) ^ 12 < x →
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
        2964e-9 / Real.log x ≤
      ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
  MertensFullGrid.Global.globalMertensStrictLower hRH

/-- Frozen benchmark window (`10^12 < x ≤ 10^15`) strict lower bound under ordinary
`RiemannHypothesis`, stated exclusively in pure Mathlib 4.36 primitives. -/
public theorem frozenWindowMertensLower (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (10 : ℝ) ^ 12 < x → x ≤ (10 : ℝ) ^ 15 →
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
        2964e-9 / Real.log x ≤
      ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
  MertensFullGrid.Global.frozenWindowMertensLower hRH

/-- Global Chebyshev one-sided bound on `(10^12, 118098000000000)` under ordinary
`RiemannHypothesis`, stated exclusively in pure Mathlib 4.36 primitives. -/
public theorem globalChebyshevGap (hRH : RiemannHypothesis) {t : ℝ}
    (ht : (10 : ℝ) ^ 12 < t) (hu : t < 118098000000000) :
    t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * Real.sqrt t :=
  MertensFullGrid.Global.globalChebyshevGap hRH ht hu

#print axioms globalMertensStrictLower
#print axioms frozenWindowMertensLower
#print axioms globalChebyshevGap

end MertensFullGrid.PureMathlib
