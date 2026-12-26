import Mathlib

namespace MertensFullGrid

open Real

/-- A lower bound on the second derivative gives a uniform upper interpolation
error of `M*(r-l)^2/8`. -/
theorem interpolate_upper {f f' f'' : ℝ → ℝ} {M l u r : ℝ}
    (h₁ : ∀ x, HasDerivAt f (f' x) x) (h₂ : ∀ x, HasDerivAt f' (f'' x) x)
    (hM : 0 ≤ M) (hcurv : ∀ x, -M ≤ f'' x) (hlu : l ≤ u) (hur : u ≤ r) :
    f u ≤ max (f l) (f r) + M * (r-l)^2 / 8 := by
  by_cases hlr : l = r
  · have hu : u = l := le_antisymm (hur.trans hlr.ge) hlu
    simp [hu, hlr]
  have hr : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (hlu.trans hur) hlr)
  let g (x : ℝ) := f x + M/2*x^2
  let g' (x : ℝ) := f' x + M*x
  have hg (x : ℝ) : HasDerivAt g (g' x) x := by
    refine ((h₁ x).add ((hasDerivAt_pow 2 x).const_mul (M/2))).congr_deriv ?_
    unfold g'
    norm_num
    ring
  have hg' (x : ℝ) : HasDerivAt g' (f'' x + M) x := by
    simpa only [g', Pi.add_def, id_eq, mul_one] using
      (h₂ x).add ((hasDerivAt_id x).const_mul M)
  have hgd : deriv g = g' := funext fun x => (hg x).deriv
  have hconv : ConvexOn ℝ Set.univ g := by
    apply convexOn_of_deriv2_nonneg' (convex_univ : Convex ℝ Set.univ)
    · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
    · rw [hgd]
      exact fun x _ => (hg' x).differentiableAt.differentiableWithinAt
    · intro x _
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, hgd, (hg' x).deriv]
      linarith only [hcurv x]
  let t := (u-l)/(r-l)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlu) hr.le
  have ht₁ : t ≤ 1 := (div_le_one hr).2 (sub_le_sub_right hur l)
  have hcomb : (1-t)*l+t*r = u := by
    dsimp [t]
    field_simp
    ring
  have H := hconv.2 (Set.mem_univ l) (Set.mem_univ r) (sub_nonneg.mpr ht₁) ht
    (by ring : (1-t)+t = 1)
  simp only [smul_eq_mul, hcomb, g] at H
  have Hmax : (1-t)*f l+t*f r ≤ max (f l) (f r) := by
    calc
      _ ≤ (1-t)*max (f l) (f r) + t*max (f l) (f r) := add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht₁))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) ht)
      _ = _ := by ring
  have Hquad : (1-t)*(M/2*l^2)+t*(M/2*r^2)-M/2*u^2 = (M/2*(r-l)^2)*(t*(1-t)) := by
    rw [← hcomb]
    ring
  have Hquarter : t*(1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t-1/2)]
  have Hcurv := mul_le_mul_of_nonneg_left Hquarter (show 0 ≤ M/2*(r-l)^2 by positivity)
  linarith only [H, Hmax, Hquad, Hcurv]

/-- For the proxy sum `∑ (2/γ) sin(γu)`, the curvature budget is exactly `2∑γ`. -/
theorem interpolate_sine {ι : Type*} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    {l u r : ℝ} (hlu : l ≤ u) (hur : u ≤ r) :
    (∑ i, 2/γ i * sin (γ i*u)) ≤
      max (∑ i, 2/γ i * sin (γ i*l)) (∑ i, 2/γ i * sin (γ i*r)) +
        (∑ i, 2*γ i) * (r-l)^2 / 8 := by
  let f (x : ℝ) := ∑ i, 2/γ i * sin (γ i*x)
  let f' (x : ℝ) := ∑ i, 2*cos (γ i*x)
  let f'' (x : ℝ) := ∑ i, -(2*γ i) * sin (γ i*x)
  have h₁ (x : ℝ) : HasDerivAt f (f' x) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine ((((hasDerivAt_id x).const_mul (γ i)).sin).const_mul (2/γ i)).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp [ne_of_gt (hγ i)]
  have h₂ (x : ℝ) : HasDerivAt f' (f'' x) x := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    refine ((((hasDerivAt_id x).const_mul (γ i)).cos).const_mul 2).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  apply interpolate_upper h₁ h₂ (show 0 ≤ ∑ i, (2:ℝ)*γ i by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num) (hγ i).le) _ hlu hur
  intro x
  unfold f''
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun i _ => le_trans (le_of_eq (mul_one _).symm)
    (mul_le_mul_of_nonpos_left (sin_le_one _) (by linarith only [hγ i]))

/-- Change the log argument of a weighted sine wave by a uniform amount. -/
theorem sine_variation {ι : Type*} [Fintype ι] (γ : ι → ℝ) (hγ : ∀ i, 0 < γ i)
    (u v : ℝ) :
    |(∑ i, 2/γ i * sin (γ i*u)) - (∑ i, 2/γ i * sin (γ i*v))| ≤
      2 * (Fintype.card ι : ℝ) * |u-v| := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i : ι, 2*|u-v| := by
      apply Finset.sum_le_sum
      intro i _
      have hg := hγ i
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2/γ i)]
      have h := Real.abs_sin_sub_sin_le (γ i*u) (γ i*v)
      rw [← mul_sub, abs_mul, abs_of_pos (hγ i)] at h
      refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2/γ i)).trans_eq ?_
      field_simp [hg.ne']
    _ = _ := by
      simp
      ring

#print axioms interpolate_upper
#print axioms interpolate_sine
#print axioms sine_variation

end MertensFullGrid
