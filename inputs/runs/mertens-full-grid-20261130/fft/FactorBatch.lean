import Factor
import LinearReplay

namespace MertensFullGrid

open MertensAdaptive MertensKernel.Phase

/-- The error of one cross factor when the coefficient has an independently
certified cap. -/
theorem cross_error_of_cap {s : ℕ} (hs : 0 < s) {w x : ℂ} (W X : Fixed)
    {e g M : ℝ} (hwu : ‖w‖ = 1) (hg : 0 ≤ g)
    (hx : ‖x-X.value s‖ ≤ e) (hw : ‖w-W.value s‖ ≤ g)
    (hX : ‖X.value s‖ ≤ M) :
    ‖w*x-(W.mul s X).value s‖ ≤ e+g*M+2/(s : ℝ) := by
  refine (cross_error hs W X hwu hx hw).trans ?_
  gcongr

/-- Compose the inner column transforms, the cross factors and a row transform.
Every row can be certified in isolation. -/
theorem factorBatchError {s p q : ℕ} (hs : 0 < s) (hs' : s ≤ 2^60)
    (hsmall : 6*2^p ≤ s) (f : ℕ → ℂ) (column cross : ℕ → Fixed)
    (row : Array Fixed) {i j : ℕ} (hi : i < 2^p)
    {e g M : ℝ} (hg : 0 ≤ g)
    (hcolumns : ∀ x < 2^p,
      ‖radixDFT (2^q) (root q) (fun y => f (x+2^p*y)) j -
        (column x).value s‖ ≤ e)
    (hcross : ∀ x < 2^p, ‖root (p+q)^(x*j) - (cross x).value s‖ ≤ g)
    (hcolumnCap : ∀ x < 2^p, ‖(column x).value s‖ ≤ M)
    (hrow : ∀ x < 2^p, row.getD x default = (cross x).mul s (column x)) :
    ‖radixDFT (2^(p+q)) (root (p+q)) f (j+2^q*i) -
      ((evaluateLinear s p row).getD i default).value s‖ ≤
      error s (e+g*M+2/(s : ℝ)) (tableError s p) (e+M) p := by
  rw [radixFactor, evaluateLinear_eq]
  refine evaluate_error hs hs' hsmall _ _ ?_ ?_ hi
  · intro x hx
    rw [hrow x hx]
    exact cross_error_of_cap hs (cross x) (column x)
      (by rw [norm_pow, root_norm, one_pow]) hg (hcolumns x hx) (hcross x hx)
      (hcolumnCap x hx)
  · intro x hx
    rw [norm_mul, norm_pow, root_norm, one_pow, one_mul]
    have h := norm_add_le
      (radixDFT (2^q) (root q) (fun y => f (x+2^p*y)) j - (column x).value s)
      ((column x).value s)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add (hcolumns x hx) (hcolumnCap x hx))

#print axioms factorBatchError

end MertensFullGrid
