import CoeffProof

namespace MertensFullGrid.Coeff

open Complex MertensAdaptive
open scoped BigOperators

private theorem value_fold (ws : List ℕ) (p : ℕ) (acc : Pair) :
    value (ws.foldl (fun a w => add a (moment w p)) acc) =
      value acc + (ws.map fun w => value (moment w p)).sum := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, add_value, List.map_cons, List.sum_cons, add_assoc]

private theorem value_difference (a b : Pair) :
    ‖value a - value b‖ ≤ (l1Distance a b : ℝ) / scale := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  simp only [value, Fixed.value, Complex.sub_re, Complex.sub_im, ← sub_div,
    abs_div, abs_of_pos hs, l1Distance, Nat.cast_add, Nat.cast_natAbs, Int.cast_abs,
    Int.cast_sub, add_div]
  exact le_rfl

/-- The total error in a bucket is its number of certified midpoint rows
times the per-row error, plus the checked discrepancy of the integer sum. -/
theorem bucket_error {ws : List ℕ} {p : ℕ} {witness : Pair}
    (hp : p < 7) (hrows : ∀ w ∈ ws, rowGuard w = true)
    (hguard : momentGuard ws p witness = true) :
    ‖(ws.map fun w => exactMoment w p).sum - value witness‖ ≤
      (ws.length : ℝ) * 3e-7 + 1e-6 := by
  have hh : ‖(ws.map fun w => exactMoment w p).sum -
      (ws.map fun w => value (moment w p)).sum‖ ≤ (ws.length : ℝ) * 3e-7 := by
    clear hguard
    induction ws with
    | nil => simp
    | cons w rest ih =>
      have hw := moment_error (hrows w (by simp)) hp
      have ht := ih (fun a ha => hrows a (by simp [ha]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
      rw [show exactMoment w p + (rest.map fun a => exactMoment a p).sum -
        (value (moment w p) + (rest.map fun a => value (moment a p)).sum) =
        (exactMoment w p - value (moment w p)) +
        ((rest.map fun a => exactMoment a p).sum -
          (rest.map fun a => value (moment a p)).sum) by ring]
      exact (norm_add_le _ _).trans (by linarith only [hw, ht])
  have hg : l1Distance (bucketMoment ws p) witness ≤ scale/1000000 := of_decide_eq_true hguard
  have hd := value_difference (bucketMoment ws p) witness
  rw [bucketMoment, value_fold, show value (0, 0) = 0 by
      apply Complex.ext <;> simp [value, Fixed.value],
    zero_add] at hd
  have hb : (l1Distance (bucketMoment ws p) witness : ℝ) / scale ≤ 1e-6 := by
    apply (div_le_iff₀ (by norm_num [scale])).2
    have hv : (l1Distance (bucketMoment ws p) witness : ℝ) ≤
        ((scale/1000000 : ℕ) : ℝ) := by exact_mod_cast hg
    exact hv.trans (by norm_num [scale])
  have ht := norm_add_le
    ((ws.map fun w => exactMoment w p).sum - (ws.map fun w => value (moment w p)).sum)
    ((ws.map fun w => value (moment w p)).sum - value witness)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans (add_le_add hh (hd.trans hb))

/-- Sum the ingress radii over the active bins. All other bins have zero
error once the input support and the midpoint partition have been checked. -/
theorem total_bucket_error (rows : ℕ → List ℕ) (f g : ℕ → ℂ)
    (hcount : (∑ k ∈ Finset.range 16400, ((rows k).length : ℝ)) ≤ 65536)
    (hactive : ∀ k < 16400, ‖f k-g k‖ ≤ ((rows k).length : ℝ)*3e-7 + 1e-6)
    (hsupport : ∀ k, 16400 ≤ k → f k = g k) :
    (∑ k ∈ Finset.range 262144, ‖f k-g k‖) ≤ 0.0361 := by
  rw [show (262144 : ℕ) = 16400 + 245744 by decide, Finset.sum_range_add]
  have hzero : (∑ k ∈ Finset.range 245744, ‖f (16400+k)-g (16400+k)‖) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [hsupport _ (by omega), sub_self, norm_zero]
  rw [hzero, add_zero]
  calc
    _ ≤ ∑ k ∈ Finset.range 16400, (((rows k).length : ℝ)*3e-7 + 1e-6) :=
      Finset.sum_le_sum fun k hk => hactive k (Finset.mem_range.mp hk)
    _ ≤ 0.0361 := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith only [hcount]

#print axioms bucket_error
#print axioms total_bucket_error

end MertensFullGrid.Coeff
