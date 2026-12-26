import TiltedPair
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace MertensFullGrid.TiltedKernel

open Complex

private theorem phase_difference (a b : ℝ) :
    ‖Complex.exp ((a : ℂ)*I)-Complex.exp ((b : ℂ)*I)‖ ≤ |a-b| := by
  have hs : (a : ℂ)*I = (b : ℂ)*I+I*((a-b : ℝ) : ℂ) := by push_cast; ring
  rw [hs, Complex.exp_add, ← mul_sub_one, norm_mul, Complex.norm_exp]
  have hr : (((b : ℂ)*I).re) = 0 := by simp [Complex.mul_re]
  rw [hr, Real.exp_zero, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a-b)

/-- Estimate the unit phase separately from the damped coefficient. This
halves the log-dependent part of the interval displacement bound. -/
theorem screen_paired_phase_drift {width g h m : ℝ} (hw : 0 ≤ width) (hm : 0 < m)
    (hg : m ≤ g) (hh : m ≤ h) (u : ℝ) :
    ‖pairedValue width u g-pairedValue width u h‖ ≤
      2*|g-h| *((|u|+2*((2/5)*width))/m + 1/m^2) := by
  let p (t : ℝ) := Complex.exp (((t*u : ℝ) : ℂ)*I)
  let a (t : ℝ) := pairedValue width 0 t
  have hcoeff := pairedValue_drift hw hm (hg.trans (le_abs_self _)) (hh.trans (le_abs_self _)) 0
  rw [abs_zero, zero_add] at hcoeff
  have hnorm : ‖a h‖ ≤ 2/m :=
    (pairedValue_norm hw (hm.trans_le hh) 0).trans
      (div_le_div_of_nonneg_left (by norm_num) hm hh)
  have hphase : ‖p g-p h‖ ≤ |g-h| *|u| := by
    refine (phase_difference (g*u) (h*u)).trans_eq ?_
    rw [show g*u-h*u = (g-h)*u by ring, abs_mul]
  have hunit : ‖p g‖ = 1 := by simp [p, Complex.norm_exp, Complex.mul_re]
  have he : a g*p g-a h*p h = (a g-a h)*p g+a h*(p g-p h) := by ring
  rw [pairedValue_phase width u g, pairedValue_phase width u h]
  change ‖a g*p g-a h*p h‖ ≤ _
  rw [he]
  calc
    _ ≤ ‖(a g-a h)*p g‖ + ‖a h*(p g-p h)‖ := norm_add_le _ _
    _ ≤ 2*|g-h| *(2*((2/5)*width)/m + 1/m^2) + (2/m)*(|g-h| *|u|) := by
      rw [norm_mul, norm_mul, hunit, mul_one]
      exact add_le_add hcoeff (mul_le_mul hnorm hphase (norm_nonneg _) (by positivity))
    _ = _ := by ring

#print axioms screen_paired_phase_drift

end MertensFullGrid.TiltedKernel
