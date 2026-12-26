import MertensFourierTaylor

namespace MertensFullGrid.TiltedKernel

open MertensKernel.Phase Complex
open scoped BigOperators

private theorem factorial_geometric_term {R : ℝ} (hR : 0 ≤ R) (d k : ℕ) :
    R^(d+k) / ((d+k).factorial : ℝ) ≤
      (R^d/(d.factorial : ℝ)) * (R/(d+1 : ℝ))^k := by
  have hfact : (d.factorial : ℝ) * (d+1 : ℝ)^k ≤ ((d+k).factorial : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_pow_le_factorial (m := d) (n := k))
  have hp : 0 < (d.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos d
  calc
    _ ≤ R^(d+k) / ((d.factorial : ℝ) * (d+1 : ℝ)^k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfact
    _ = _ := by rw [pow_add, div_pow]; ring

/-- Geometric majorant of the exponential Taylor tail. This also works for
radii greater than one, where the left spectral grid's largest residual lies. -/
theorem exp_taylor_geometric (z : ℂ) (d : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hcap : R < (d+1 : ℝ)) (hz : ‖z‖ ≤ R) :
    ‖Complex.exp z - ∑ m ∈ Finset.range d, z^m/(m.factorial : ℂ)‖ ≤
      (R^d/(d.factorial : ℝ))/(1-R/(d+1 : ℝ)) := by
  have hq₀ : 0 ≤ R/(d+1 : ℝ) := by positivity
  have hq : R/(d+1 : ℝ) < 1 := (div_lt_one (by positivity)).2 hcap
  rw [← CauSeq.lim_const (abv := norm) (∑ m ∈ Finset.range d, _), Complex.exp_def,
    sub_eq_add_neg, ← CauSeq.lim_neg, CauSeq.lim_add, ← lim_norm]
  refine CauSeq.lim_le (CauSeq.le_of_exists ⟨d, fun j hj => ?_⟩)
  change ‖(∑ m ∈ Finset.range j, z^m/(m.factorial : ℂ)) -
    ∑ m ∈ Finset.range d, z^m/(m.factorial : ℂ)‖ ≤ _
  rw [← Finset.sum_Ico_eq_sub _ hj]
  calc
    _ ≤ ∑ m ∈ Finset.Ico d j, ‖z^m/(m.factorial : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.Ico d j, R^m/(m.factorial : ℝ) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity)
    _ = ∑ k ∈ Finset.range (j-d), R^(d+k)/((d+k).factorial : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range]
    _ ≤ ∑ k ∈ Finset.range (j-d), (R^d/(d.factorial : ℝ)) * (R/(d+1 : ℝ))^k :=
      Finset.sum_le_sum (fun k _ => factorial_geometric_term hR d k)
    _ ≤ _ := by
      have hs := (summable_geometric_of_lt_one hq₀ hq).mul_left (R^d/(d.factorial : ℝ))
      have h := hs.sum_le_tsum (Finset.range (j-d)) (fun k _ => by positivity)
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq, ← div_eq_mul_inv] at h
      exact h

theorem phase_taylor_geometric (s : ℝ) (d : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hcap : R < (d+1 : ℝ)) (hs : |s| ≤ R) :
    ‖unitPhase s-phaseTaylor d s‖ ≤ (R^d/(d.factorial : ℝ))/(1-R/(d+1 : ℝ)) := by
  have hz : ‖(s : ℂ)*Complex.I‖ ≤ R := by
    simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hs
  exact exp_taylor_geometric _ _ hR hcap hz

/-- The ceiling used by the fine first-band grid and the uniform phase
radius for a residual carrier of magnitude at most 3.142. -/
theorem first_grid_geometry :
    Real.log 2 ≤ 2907270/4194304 ∧ 3.142*(Real.log 2/2 + 1/4194304) ≤ 1.09 := by
  have h := (abs_le.mp Real.log_two_near_10).2
  constructor <;> linarith only [h]

/-- Once the amplitude and curvature budgets have been checked, these are
the two deterministic losses in the fine first-band grid. -/
theorem first_grid_budget :
    (22.283 : ℝ)*((1.09^9/(Nat.factorial 9 : ℝ))/(1-1.09/10)) ≤ 0.00015 ∧
      (1742365585349 : ℝ)*(1/4194304)^2/8 ≤ 0.012381 := by
  norm_num [Nat.factorial]

#print axioms exp_taylor_geometric
#print axioms phase_taylor_geometric
#print axioms first_grid_geometry
#print axioms first_grid_budget

end MertensFullGrid.TiltedKernel
