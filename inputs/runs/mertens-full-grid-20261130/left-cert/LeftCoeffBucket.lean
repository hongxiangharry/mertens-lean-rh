module
public import LeftCoeffProof
public import LeftFFTBridge
@[expose] public section

namespace MertensFullGrid.LeftCoeff

open Complex MertensAdaptive MertensKernel.Phase MertensFullGrid.TiltedKernel MertensFullGrid.Fast
open MertensFullGrid.LeftCert
open scoped BigOperators

set_option maxHeartbeats 4000000

noncomputable def exactMoment (originNum centerNum : ℤ) (p : ℕ) (w : ℕ) : ℂ :=
  amplitudePolynomial 0.00000486 (gamma w) 40 *
    unitPhase (gamma w * ((originNum : ℝ) / (scale : ℝ)) -
      (bin w : ℝ) * (2 * Real.pi) * ((centerNum : ℝ) / (scale : ℝ))) *
    ((((gamma w - (bin w : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) ^ p / (Nat.factorial p : ℂ))

private theorem foldl_add_value {α : Type*} (f : α → Pair) (xs : List α) (init : Pair) :
    value (xs.foldl (fun acc x => add acc (f x)) init) =
      value init + (xs.map (fun x => value (f x))).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_value, add_assoc]

theorem bucketMoment_value (originNum centerNum : ℤ) (items : List (ℕ × Pair)) (p : ℕ) :
    value (bucketMoment originNum centerNum items p) =
      (items.map (fun item => value (moment originNum centerNum item.2 item.1 p))).sum := by
  unfold bucketMoment
  simpa [zero_value] using foldl_add_value (fun item : ℕ × Pair => moment originNum centerNum item.2 item.1 p) items (0, 0)

theorem bucket_error (originNum centerNum : ℤ) (m p : ℕ) (items : List (ℕ × Pair)) (witness : Pair)
    (hcenter : |centerNum| ≤ (scale : ℤ))
    (hp : p < 7)
    (hbg : bucketGuard originNum centerNum m items = true)
    (hmg : momentGuard originNum centerNum items p witness = true)
    (ha_norm : ∀ item ∈ items, ‖amplitudePolynomial 0.00000486 (gamma item.1) 40‖ ≤ 1 / 4) :
    ‖value witness - (items.map (fun item => exactMoment originNum centerNum p item.1)).sum‖ ≤
      (items.length : ℝ) * (12 / 10 ^ 10) + 1 / 10 ^ 10 := by
  have h1 : ‖value (bucketMoment originNum centerNum items p) -
      (items.map (fun item => exactMoment originNum centerNum p item.1)).sum‖ ≤
      (items.length : ℝ) * (12 / 10 ^ 10) := by
    clear hmg
    rw [bucketMoment_value]
    induction items with
    | nil => simp
    | cons item rest ih =>
      simp only [bucketGuard, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hbg
      obtain ⟨⟨⟨_, hrg⟩, hamp⟩, hbg_rest⟩ := hbg
      have hitem := moment_error originNum centerNum item.2 item.1 p hcenter hrg hamp hp
        (ha_norm item (by simp))
      have hrest := ih hbg_rest (fun x hx => ha_norm x (by simp [hx]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hsplit : (value (moment originNum centerNum item.2 item.1 p) +
            (rest.map (fun item => value (moment originNum centerNum item.2 item.1 p))).sum) -
          (exactMoment originNum centerNum p item.1 +
            (rest.map (fun item => exactMoment originNum centerNum p item.1)).sum) =
          (value (moment originNum centerNum item.2 item.1 p) - exactMoment originNum centerNum p item.1) +
          ((rest.map (fun item => value (moment originNum centerNum item.2 item.1 p))).sum -
            (rest.map (fun item => exactMoment originNum centerNum p item.1)).sum) := by ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ((add_le_add hitem hrest).trans ?_)
      ring_nf; exact le_rfl
  have h2 : ‖value witness - value (bucketMoment originNum centerNum items p)‖ ≤ 1 / 10 ^ 10 := by
    unfold momentGuard at hmg
    simp only [decide_eq_true_eq] at hmg
    rw [norm_sub_rev]
    have hdist : ‖value (bucketMoment originNum centerNum items p) - value witness‖ ≤
        (l1Distance (bucketMoment originNum centerNum items p) witness : ℝ) / (scale : ℝ) := by
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      have hsp : (0 : ℝ) < scale := by norm_num [scale]
      simp only [value, Fixed.value, l1Distance, Complex.sub_re, Complex.sub_im,
        ← sub_div, abs_div, abs_of_pos hsp, ← add_div, Nat.cast_add, Nat.cast_natAbs,
        Int.cast_abs, Int.cast_sub, le_refl]
    refine hdist.trans ?_
    have hsp : (0 : ℝ) < scale := by norm_num [scale]
    have hle : (l1Distance (bucketMoment originNum centerNum items p) witness : ℝ) ≤
        ((scale / 10000000000 : ℕ) : ℝ) := by exact_mod_cast hmg
    have hfl : ((scale / 10000000000 : ℕ) : ℝ) * 10000000000 ≤ (scale : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self scale 10000000000
    have hdiv : (l1Distance (bucketMoment originNum centerNum items p) witness : ℝ) ≤
        (scale : ℝ) / 10000000000 := hle.trans ((le_div_iff₀ (by norm_num)).2 hfl)
    refine (div_le_div_of_nonneg_right hdiv hsp.le).trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hsp]
  have htri := norm_add_le
    (value witness - value (bucketMoment originNum centerNum items p))
    (value (bucketMoment originNum centerNum items p) -
      (items.map (fun item => exactMoment originNum centerNum p item.1)).sum)
  rw [sub_add_sub_cancel] at htri
  exact htri.trans (add_le_add h2 h1 |>.trans (by linarith))

theorem dft_input_error {d : ℕ} (j : ℕ) (f g : ℕ → ℂ) {N : ℕ} (hN : N ≤ 2 ^ d)
    (hf0 : ∀ k, N ≤ k → k < 2 ^ d → f k = 0)
    (hg0 : ∀ k, N ≤ k → k < 2 ^ d → g k = 0)
    {B : ℝ} (hsum : (∑ k ∈ Finset.range N, ‖f k - g k‖) ≤ B) :
    ‖radixDFT (2 ^ d) (root d) f j - radixDFT (2 ^ d) (root d) g j‖ ≤ B := by
  unfold radixDFT
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hsplit : ∑ k ∈ Finset.range (2 ^ d), ‖f k * root d ^ (k * j) - g k * root d ^ (k * j)‖ =
      ∑ k ∈ Finset.range N, ‖f k - g k‖ := by
    have h1 : ∀ k ∈ Finset.range (2 ^ d),
        ‖f k * root d ^ (k * j) - g k * root d ^ (k * j)‖ = ‖f k - g k‖ := by
      intro k _
      rw [← sub_mul, norm_mul, norm_pow, root_norm, one_pow, mul_one]
    rw [Finset.sum_congr rfl h1]
    symm
    refine Finset.sum_subset (Finset.range_mono hN) fun k hk hkn => ?_
    have hk1 : k < 2 ^ d := Finset.mem_range.mp hk
    have hk2 : N ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hkn)
    rw [hf0 k hk2 hk1, hg0 k hk2 hk1, sub_self, norm_zero]
  rw [hsplit]
  exact hsum

theorem total_bucket_budget :
    (2001052 : ℝ) * (12 / 10 ^ 10) + (180250 : ℝ) * (1 / 10 ^ 10) ≤ 25 / 10000 := by
  norm_num

#print axioms bucket_error
#print axioms dft_input_error
#print axioms total_bucket_budget

end MertensFullGrid.LeftCoeff
