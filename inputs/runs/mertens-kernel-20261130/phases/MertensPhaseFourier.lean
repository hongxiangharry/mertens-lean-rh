import MertensPhase

/-! A sine-only certificate interface for the oscillatory finite-zero score. -/

namespace MertensKernel.Phase

open Complex MertensFiniteZeroScore
open scoped BigOperators

noncomputable def proxyScore (u γ : ℝ) : ℝ := (1 - Real.sin (γ * u)) / γ

noncomputable def proxyError (k γ : ℝ) : ℝ := 1 / γ^2 + 2 / k

private theorem coefficient_error {k γ : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    ‖coefficient k (critical γ) - (-Complex.I / γ)‖ ≤ (1/2)/γ^2 + 1/k := by
  let z := critical γ
  have hz : γ ≤ ‖z‖ := (le_abs_self γ).trans (by simpa [z] using Complex.abs_im_le_norm z)
  have hzk : k ≤ ‖z + (k : ℂ)‖ := by
    have hre := Complex.re_le_norm (z+(k:ℂ))
    simp [z] at hre
    linarith only [hre]
  have hn : z ≠ 0 := norm_pos_iff.mp (hγ.trans_le hz)
  have hn' : z+(k:ℂ) ≠ 0 := norm_pos_iff.mp (hk.trans_le hzk)
  have hnγ : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.ne'
  have he : coefficient k z - (-I / γ) = (1/2 : ℂ)*I/(z*γ) - 1/(z+k) := by
    unfold coefficient
    field_simp [hn, hn', hnγ]
    dsimp [z, critical]
    ring_nf
    simp
    ring
  change ‖coefficient k z - _‖ ≤ _
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hγ]
    have hhalf : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by norm_num
    rw [hhalf, pow_two]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hz hγ.le)
  · rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hk hzk

/-- Two-sided comparison with the real-weight sine proxy. -/
theorem proxyScore_error {y k γ : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    |normalizedScore y k (critical γ) - proxyScore (Real.log y) γ| ≤ proxyError k γ := by
  let w := coefficient k (critical γ)
  let v : ℂ := -I / γ
  let p := phase y γ
  have hp : ‖p‖ = 1 := by simp [p, phase, Complex.norm_exp]
  have hv : ‖v‖ = 1/γ := by simp [v, Real.norm_eq_abs, abs_of_pos hγ]
  have hs : (v*p).re = Real.sin (γ*Real.log y)/γ := by
    dsimp [v, p, phase]
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp [Complex.mul_re]
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hr := Complex.abs_re_le_norm ((w-v)*p)
  rw [norm_mul, hp, mul_one, sub_mul, sub_re] at hr
  have hn := abs_norm_sub_norm_le w v
  have hdiff : ‖w-v‖ ≤ (1/2)/γ^2+1/k := coefficient_error hγ hk
  have he : normalizedScore y k (critical γ) - proxyScore (Real.log y) γ =
      (‖w‖ - ‖v‖) - ((w*p).re - (v*p).re) := by
    unfold normalizedScore proxyScore
    rw [critical_im]
    change ‖w‖ - (w*p).re - ((1-Real.sin (γ*Real.log y))/γ) = _
    rw [hv, hs, sub_div]
    ring
  rw [he, proxyError]
  calc
    _ ≤ |‖w‖ - ‖v‖| + |(w*p).re - (v*p).re| := by
      simpa only [sub_zero, zero_sub, abs_neg] using
        (abs_sub_le (‖w‖ - ‖v‖) 0 ((w*p).re - (v*p).re))
    _ ≤ ((1/2)/γ^2+1/k) + ((1/2)/γ^2+1/k) :=
      add_le_add (hn.trans hdiff) (hr.trans hdiff)
    _ = 1/γ^2 + 2/k := by ring

/-- Lowering the proxy by its error costs at most twice that error compared with the exact term. -/
theorem proxyLower_close {y k γ : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    normalizedScore y k (critical γ) - 2 * proxyError k γ ≤
      proxyScore (Real.log y) γ - proxyError k γ := by
  have h := (le_abs_self _).trans (proxyScore_error (y := y) hγ hk)
  linarith only [h]

set_option maxHeartbeats 1000000 in
/-- The normalized sine term is 1-Lipschitz in the log coordinate. -/
theorem proxy_drift {γ : ℝ} (hγ : 0 < γ) (u v : ℝ) :
    |Real.sin (γ * u) / γ - Real.sin (γ * v) / γ| ≤ |u-v| := by
  have h := Real.abs_sin_sub_sin_le (γ*u) (γ*v)
  rw [← mul_sub, abs_mul, abs_of_pos hγ] at h
  rw [← sub_div, abs_div, abs_of_pos hγ]
  exact (div_le_iff₀ hγ).2 (h.trans_eq (mul_comm γ _))

/-- A lower mass bound, an upper weighted sine transform, and an upper proxy penalty
certify the paired score throughout the given radius around the log midpoint. -/
theorem proxyFourier_lower {n : ℕ} {t : Fin n → ℝ}
    (hpos : ∀ i, 0 < t i) (hinj : Function.Injective t)
    (hzeros : ∀ i, riemannZeta (critical (t i)) = 0)
    {y k u radius mass wave penalty : ℝ} (hk : 0 < k)
    (hlog : |Real.log y - u| ≤ radius)
    (hmass : mass ≤ 2 * (∑ i, 1/t i))
    (hwave : 2 * (∑ i, Real.sin (t i * u) / t i) ≤ wave)
    (hpenalty : 2 * (∑ i, proxyError k (t i)) ≤ penalty) :
    ∃ F : Finset Zero, mass - wave - penalty - 2 * (n : ℝ) * radius ≤
      ∑ ρ ∈ F, normalizedScore y k ρ := by
  obtain ⟨F, hF⟩ := pairScore_sum hpos hinj hzeros y k
  refine ⟨F, ?_⟩
  have hterm (i : Fin n) : (1 / t i - Real.sin (t i * u) / t i) - proxyError k (t i) - radius ≤
      normalizedScore y k (critical (t i)) := by
    have h := FiniteScoreNumerical.score_sine (x := y) (hpos i) hk
    change proxyScore (Real.log y) (t i) - proxyError k (t i) ≤ _ at h
    unfold proxyScore at h
    rw [sub_div] at h
    have hd := (le_abs_self _).trans ((proxy_drift (hpos i) (Real.log y) u).trans hlog)
    linarith only [h, hd]
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  linarith only [hsum, hF, hmass, hwave, hpenalty]

/-- One can verify the mass and penalty from individually rounded rational rows.
Giving all row witnesses a common denominator keeps the two sums small. -/
theorem proxyScalars_of_brackets {n : ℕ} {t : Fin n → ℝ}
    {lo hi massRow penaltyRow : Fin n → ℚ} {k mass penalty : ℚ}
    (hpos : ∀ i, 0 < lo i)
    (hbracket : ∀ i, (lo i : ℝ) ≤ t i ∧ t i ≤ (hi i : ℝ))
    (hrow : ∀ i, massRow i ≤ 1 / hi i ∧ 1 / (lo i)^2 + 2 / k ≤ penaltyRow i)
    (hMass : mass ≤ 2 * (∑ i, massRow i))
    (hPenalty : 2 * (∑ i, penaltyRow i) ≤ penalty) :
    (mass : ℝ) ≤ 2 * (∑ i, 1 / t i) ∧
      2 * (∑ i, proxyError (k : ℝ) (t i)) ≤ (penalty : ℝ) := by
  have hm (i : Fin n) : (massRow i : ℝ) ≤ 1 / t i := by
    have hp : 0 < (lo i : ℝ) := by exact_mod_cast hpos i
    have hr : (massRow i : ℝ) ≤ 1 / (hi i : ℝ) := by exact_mod_cast (hrow i).1
    exact hr.trans (one_div_le_one_div_of_le (hp.trans_le (hbracket i).1) (hbracket i).2)
  have he (i : Fin n) : proxyError (k : ℝ) (t i) ≤ (penaltyRow i : ℝ) := by
    have hp : 0 < (lo i : ℝ) := by exact_mod_cast hpos i
    have hr : 1 / (lo i : ℝ)^2 + 2 / (k : ℝ) ≤ (penaltyRow i : ℝ) := by
      exact_mod_cast (hrow i).2
    unfold proxyError
    refine le_trans ?_ hr
    gcongr
    exact (hbracket i).1
  have hM := (Rat.cast_le (K := ℝ)).2 hMass
  have hP := (Rat.cast_le (K := ℝ)).2 hPenalty
  push_cast at hM hP
  constructor
  · exact hM.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hm i) (by norm_num))
  · exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => he i) (by norm_num)).trans hP

#print axioms proxyScore_error
#print axioms proxyLower_close
#print axioms proxy_drift
#print axioms proxyFourier_lower
#print axioms proxyScalars_of_brackets

end MertensKernel.Phase
