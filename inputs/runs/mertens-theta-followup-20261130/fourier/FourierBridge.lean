import Conjectures.Goldbach.RHFourWheelMertensLower

open Real MertensFiniteZeroScore

namespace MertensFourier

abbrev exponent : ℕ := 1550001
abbrev shift : ℕ := 5600000

noncomputable def spectral : ℝ :=
  Real.log (((exponent : ℝ) + 1/2) / Real.pi)^2 / (2 * Real.pi) + 0.2462

noncomputable def triangle : ℝ :=
  (2.309 : ℝ) * shift * ((shift : ℝ)-1) + 536000 * shift

noncomputable def budgetAt (u : ℝ) : ℝ := 2964e-9*u + 0.83865*√u

/-- Minimum unnormalised saving from a selected finite set of zeros. The unit for taking
the floor of the original real argument is included in the constant four. -/
noncomputable def requiredSaving (y : ℝ) : ℝ :=
  y / ((exponent : ℝ)+1) + (√y+1) * spectral + 4 - shift +
    (exponent : ℝ)/y * triangle - budgetAt (y-shift)

/-- Algebraic form used by the complex-ball grid. -/
noncomputable def normalizedRequired (y : ℝ) : ℝ :=
  spectral - (2964e-9 - 1/((exponent : ℝ)+1)) * √y +
    (spectral+4-shift + 2964e-9*shift) / √y +
    (exponent : ℝ)*triangle / (y*√y) - 0.83865 * √(1-(shift : ℝ)/y)

theorem normalizedRequired_eq {y : ℝ} (hy : 0 < y) (hd : (shift : ℝ) ≤ y) :
    normalizedRequired y = requiredSaving y / √y := by
  unfold normalizedRequired requiredSaving budgetAt
  have harg : 1 - (shift : ℝ)/y = (y-(shift : ℝ))/y := by field_simp
  rw [harg, Real.sqrt_div (sub_nonneg.mpr hd)]
  have hsq := Real.sq_sqrt hy.le
  have hv := Real.sqrt_pos.mpr hy
  generalize hvdef : √y = v at *
  rw [← hsq]
  field_simp [ne_of_gt hv]
  ring

/-- The finite spectral inequality to be provided by a certificate. -/
def FiniteScoreBound : Prop :=
  ∀ a : ℕ, 40000000000000 ≤ a → a ≤ 118098000000000 →
    let y : ℝ := (a+shift : ℕ)
    ∃ F : Finset MertensFiniteZeroScore.Zero,
      normalizedRequired y ≤ ∑ z ∈ F, normalizedScore y exponent z

private theorem boundSpectral (hRH : RiemannHypothesis) :
    (exponent : ℝ) * SchoenfeldRH.zeroSumW (exponent+1/2 : ℝ) ≤ spectral := by
  let b : ℝ := (exponent : ℝ) + 1/2
  have h := GoldbachMertensTight.zeroSum_sharp hRH b (by norm_num [b, exponent])
  exact (mul_le_mul_of_nonneg_right (show (exponent : ℝ) ≤ b by dsimp [b]; linarith)
    (SchoenfeldRH.zeroSumW_nonneg _)).trans h

/-- RH and the selected-zero score bound imply the pointwise deficit throughout the
closed interval, including non-integral arguments. -/
theorem budgetOfFloorScore (hRH : RiemannHypothesis)
    {x : ℝ} (hx : 40000000000000 ≤ x) (hu : x ≤ 118098000000000)
    (hScore :
      ∃ F : Finset Zero,
        normalizedRequired ((⌊x⌋₊ + shift : ℕ) : ℝ) ≤
          ∑ z ∈ F, normalizedScore ((⌊x⌋₊ + shift : ℕ) : ℝ) exponent z) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*√x := by
  let a := ⌊x⌋₊
  let y : ℝ := (a+shift : ℕ)
  have ha : 40000000000000 ≤ a := Nat.le_floor (by exact_mod_cast hx)
  have hax : (a : ℝ) ≤ x := Nat.floor_le (by linarith only [hx])
  have hxa : x < (a : ℝ) + 1 := Nat.lt_floor_add_one x
  have hau : a ≤ 118098000000000 := by exact_mod_cast hax.trans hu
  have hy : y = a+(shift : ℝ) := by dsimp [y]; push_cast; rfl
  have hy' : y-(shift : ℝ) = a := by rw [hy]; ring
  obtain ⟨F, hN⟩ := hScore
  change normalizedRequired y ≤ ∑ z ∈ F, normalizedScore y exponent z at hN
  have hypos : 0 < y := by rw [hy]; positivity
  rw [normalizedRequired_eq hypos (by rw [hy]; exact le_add_of_nonneg_left (Nat.cast_nonneg a))] at hN
  have hF := (div_le_iff₀ (Real.sqrt_pos.mpr hypos)).mp hN
  rw [mul_comm _ (√y)] at hF
  have h := Conjectures.Goldbach.RHFiniteZeroMertensDeficit hRH a shift exponent
    (by omega) (by decide) (by decide) (by dsimp [shift]; omega) F
  change (a : ℝ) - Chebyshev.psi a + √y * (∑ z ∈ F, normalizedScore y exponent z) ≤
    y/((exponent : ℝ)+1) + (√y+1) * ((exponent : ℝ)*SchoenfeldRH.zeroSumW (exponent+1/2 : ℝ)) +
    3 - shift + (exponent : ℝ)/y*triangle at h
  have hspec := mul_le_mul_of_nonneg_left (boundSpectral hRH)
    (show 0 ≤ √y+1 by positivity)
  unfold requiredSaving at hF
  rw [hy'] at hF
  unfold budgetAt at hF
  have hs := Real.sqrt_le_sqrt hax
  rw [Chebyshev.psi_eq_psi_coe_floor x]
  change x-Chebyshev.psi (a:ℝ) ≤ _
  linarith only [hF,h,hspec,hs,hxa,hax]

theorem budget (hRH : RiemannHypothesis) (hScore : FiniteScoreBound)
    {x : ℝ} (hx : 40000000000000 ≤ x) (hu : x ≤ 118098000000000) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*√x :=
  budgetOfFloorScore hRH hx hu (hScore _ (Nat.le_floor (by exact_mod_cast hx))
    (by exact_mod_cast (Nat.floor_le (by linarith only [hx] : 0 ≤ x)).trans hu))

#print axioms MertensFourier.budgetOfFloorScore
#print axioms MertensFourier.normalizedRequired_eq
#print axioms MertensFourier.budget

end MertensFourier
