import FastFFT
import FixedHorner
import TiltedGridDFT

namespace MertensFullGrid.TiltedKernel

open MertensFullGrid.Fast
open scoped BigOperators

/-- Reuse the audited coordinate comparator on the real component. -/
def referenceRealClose (cap : Nat) (refs : List Int) (zs : List C) : Bool :=
  referenceClose cap refs (zs.map Prod.swap)

theorem referenceRealClose_sound {cap : Nat} {refs : List Int} {zs : List C}
    (h : referenceRealClose cap refs zs = true) {i : Nat} (hi : i < refs.length) :
    ((zs.getD i (0,0)).1 - refs.getD i 0).natAbs ≤ cap := by
  have he : ((zs.map Prod.swap).getD i (0,0)).2 = (zs.getD i (0,0)).1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD]
    cases zs[i]? <;> rfl
  have hp := referenceClose_sound h hi
  rwa [he] at hp

/-- A signed real Horner comparison uses one scale and a rational grid
coordinate. Each floored division costs at most one unit. -/
theorem real_horner_upper {n s : ℕ} (hn : 0 < n) (hs : 0 < s)
    (v cap : Int) (terms : ℕ) (refs : ℕ → Int) (center : ℕ → ℂ)
    (hv : |(v : ℝ)/n| ≤ 1)
    (hcenter : ∀ p < terms, (center p).re = (refs p : ℝ)/s)
    (hcheck : hornerInt n v terms refs ≤ cap) :
    (∑ p ∈ Finset.range terms, (((v : ℝ)/n : ℝ) : ℂ)^p*center p).re ≤
      (cap : ℝ)/s + (terms : ℝ)/s := by
  have hp :
      (∑ p ∈ Finset.range terms, (((v : ℝ)/n : ℝ) : ℂ)^p*center p).re =
        hornerReal ((v : ℝ)/n) terms (fun i => (refs i : ℝ)/s) := by
    rw [hornerReal_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hcenter i (Finset.mem_range.mp hi), mul_comm]
  have hb := (le_abs_self _).trans (horner_error hn hs v hv terms refs)
  have hc : (hornerInt n v terms refs : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hcheck
  have hd := div_le_div_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) s)
  rw [hp]
  linarith only [hb, hd]

#print axioms referenceRealClose_sound
#print axioms real_horner_upper

end MertensFullGrid.TiltedKernel
