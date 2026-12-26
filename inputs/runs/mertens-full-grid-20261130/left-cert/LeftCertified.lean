module
public import LeftBandBridge
import LeftZeroIngress
import LeftMCBounds
import Band0Certified
import Band1Certified
import Band1Bridge
import Band2Certified
import Band3Certified
import Band4Certified

namespace MertensFullGrid.LeftCert

open Complex MertensZeroReplay MertensFullGrid.LeftCoeff MertensFullGrid.TiltedKernel
open MertensFullGrid.TiltedKernel.Cutoff1240000
open scoped BigOperators

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- Dyadic log upper bound: for `y = 2^k * (1 - z)` with `|z| ≤ 1/3`, `Real.log y` is bounded
above by the 8-term Taylor sum + geometric tail. -/
private theorem log_le_dyadic {y : ℝ} (k : ℕ) {B : ℝ}
    (_hy : 0 < y)
    (hz : |1 - y / (2 : ℝ) ^ k| ≤ 1 / 3)
    (hB : (k : ℝ) * 0.6931471807 -
      (∑ j ∈ Finset.range 8, (1 - y / (2 : ℝ) ^ k) ^ (j + 1) / ((j : ℝ) + 1)) +
      (1 / 3 : ℝ) ^ 9 / (1 - 1 / 3) ≤ B) :
    Real.log y ≤ B := by
  let z : ℝ := 1 - y / (2 : ℝ) ^ k
  have hz1 : |z| < 1 := lt_of_le_of_lt hz (by norm_num)
  have hgeom : |z| ^ (8 + 1) / (1 - |z|) ≤ (1 / 3 : ℝ) ^ 9 / (1 - 1 / 3) := by
    have hnum : |z| ^ 9 ≤ (1 / 3 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hz 9
    have hden : (1 - 1 / 3 : ℝ) ≤ 1 - |z| := by linarith only [hz]
    exact div_le_div₀ (by positivity) hnum (by norm_num) hden
  have herr := (abs_le.mp ((Real.abs_log_sub_add_sum_range_le hz1 8).trans hgeom)).2
  have hy_eq : y = (2 : ℝ) ^ k * (1 - z) := by
    dsimp [z]; field_simp; ring
  have h1mz : 0 < 1 - z := sub_pos.mpr ((le_abs_self _).trans_lt hz1)
  have htwo := (abs_le.mp Real.log_two_near_10).2
  rw [hy_eq, Real.log_mul (by positivity) h1mz.ne', Real.log_pow]
  have hk2 : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * 0.6931471807 :=
    mul_le_mul_of_nonneg_left (by norm_num at htwo; linarith only [htwo]) (Nat.cast_nonneg k)
  linarith only [herr, hk2, hB]

private theorem log_ge_dyadic {y : ℝ} (k : ℕ) {A : ℝ}
    (_hy : 0 < y)
    (hz : |1 - y / (2 : ℝ) ^ k| ≤ 1 / 3)
    (hA : A ≤ (k : ℝ) * 0.6931471804 -
      (∑ j ∈ Finset.range 8, (1 - y / (2 : ℝ) ^ k) ^ (j + 1) / ((j : ℝ) + 1)) -
      (1 / 3 : ℝ) ^ 9 / (1 - 1 / 3)) :
    A ≤ Real.log y := by
  let z : ℝ := 1 - y / (2 : ℝ) ^ k
  have hz1 : |z| < 1 := lt_of_le_of_lt hz (by norm_num)
  have hgeom : |z| ^ (8 + 1) / (1 - |z|) ≤ (1 / 3 : ℝ) ^ 9 / (1 - 1 / 3) := by
    have hnum : |z| ^ 9 ≤ (1 / 3 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hz 9
    have hden : (1 - 1 / 3 : ℝ) ≤ 1 - |z| := by linarith only [hz]
    exact div_le_div₀ (by positivity) hnum (by norm_num) hden
  have herr := (abs_le.mp ((Real.abs_log_sub_add_sum_range_le hz1 8).trans hgeom)).1
  have hy_eq : y = (2 : ℝ) ^ k * (1 - z) := by
    dsimp [z]; field_simp; ring
  have h1mz : 0 < 1 - z := sub_pos.mpr ((le_abs_self _).trans_lt hz1)
  have htwo := (abs_le.mp Real.log_two_near_10).1
  rw [hy_eq, Real.log_mul (by positivity) h1mz.ne', Real.log_pow]
  have hk2 : (k : ℝ) * 0.6931471804 ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left (by norm_num at htwo; linarith only [htwo]) (Nat.cast_nonneg k)
  linarith only [herr, hk2, hA]

/-- Connect the full low-spectrum tilted sum at `x ∈ [10^12, 4e13]` to `signedWave leftAmp leftGamma (Real.log x) + 0.041`. -/
private theorem low_sum_le_signedWave_add (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 10 ^ 12 ≤ x) (hu : x ≤ 40000000000000) :
    (∑' z : MertensAdaptive.FixedBox.Low Cutoff1240000.screenHeight,
        tiltedTerm Cutoff1240000.width x z.val).re ≤
      signedWave leftAmp leftGamma (Real.log x) + 0.041 := by
  have hxpos : 0 < x := by linarith only [hx]
  have hlog_lo : (27.284448 : ℝ) ≤ Real.log x := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hx)
    exact log_ge_dyadic 40 (by norm_num) (by norm_num [abs_le])
      (by norm_num [Finset.sum_range_succ])
  have hlog_hi : Real.log x ≤ (31.321769 : ℝ) := by
    refine le_trans (Real.log_le_log hxpos hu) ?_
    exact log_le_dyadic 45 (by norm_num) (by norm_num [abs_le])
      (by norm_num [Finset.sum_range_succ])
  have habs_u : |Real.log x| ≤ 32 := abs_le.mpr ⟨by linarith only [hlog_lo], by linarith only [hlog_hi]⟩
  have hlen_rows : MertensLeftZeros2001052.rows.length = 2001052 := MertensLeftZeros2001052.rows_length
  have hlen_eq : MertensLeftZeros2001052.rows.length = LeftMCTotal.entries.length := by
    rw [hlen_rows, LeftMCTotal.entries_length]
  have hhi_ord : ∀ i : Fin MertensLeftZeros2001052.rows.length,
      MertensLeftZeros2001052.certified.ordinate i ≤ Cutoff1240000.screenHeight := by
    intro i
    have hin := List.all_eq_true.mp all_left_zeros_in_range _ (List.getElem_mem i.isLt)
    exact (MertensLeftZeros2001052.certified.ordinate_mem i).2.le.trans (bracket_upper_le_screenHeight hin)
  have hsel := left_low_sum_le_selected hRH
    (MertensGamma.gamma_bounds.2.trans (by norm_num))
    MertensLeftZeros2001052.certified
    (by omega) hhi_ord left_poisson_mass (x := x)
  -- Bound each pairedValue by leftAmp * exp(i * leftGamma * log x) + drift
  have hterm : ∀ i : Fin MertensLeftZeros2001052.rows.length,
      (pairedValue Cutoff1240000.width (Real.log x) (MertensLeftZeros2001052.certified.ordinate i)).re -
        (leftAmp ⟨i.val, by omega⟩ *
          Complex.exp (((leftGamma ⟨i.val, by omega⟩ * Real.log x : ℝ) : ℂ) * I)).re ≤
        (bracketDriftUnits MertensLeftZeros2001052.rows[i.val] : ℝ) / 10 ^ 12 + 1e-17 := by
    intro i
    have hin := List.all_eq_true.mp all_left_zeros_in_range _ (List.getElem_mem i.isLt)
    have hdrift := bracket_phase_drift_le hin (MertensLeftZeros2001052.certified.ordinate_mem i) habs_u
    have hmid_eq : (MertensLeftZeros2001052.rows[i.val].lower + MertensLeftZeros2001052.rows[i.val].upper) / 2 =
        leftGamma ⟨i.val, by omega⟩ := by
      have h1 := congrArg (fun xs : List ℕ => xs[i.val]?) left_midpoints_eq_mc_gcodes
      simp only [List.getElem?_map, List.getElem?_eq_getElem i.isLt,
        List.getElem?_eq_getElem (by omega : i.val < LeftMCTotal.entries.length),
        Option.map_some, Option.some.injEq] at h1
      rw [Bracket.lower_eq, Bracket.upper_eq]
      unfold leftGamma denominator
      simp only [Fin.getElem_fin, ← h1]
      push_cast
      ring
    rw [hmid_eq] at hdrift
    have hre : (pairedValue 0.00000486 (Real.log x) (MertensLeftZeros2001052.certified.ordinate i) -
        leftAmp ⟨i.val, by omega⟩ *
          Complex.exp (((leftGamma ⟨i.val, by omega⟩ * Real.log x : ℝ) : ℂ) * I)).re ≤
        ‖pairedValue 0.00000486 (Real.log x) (MertensLeftZeros2001052.certified.ordinate i) -
          leftAmp ⟨i.val, by omega⟩ *
            Complex.exp (((leftGamma ⟨i.val, by omega⟩ * Real.log x : ℝ) : ℂ) * I)‖ :=
      Complex.re_le_norm _
    have hw_eq : Cutoff1240000.width = (0.00000486 : ℝ) := by norm_num [Cutoff1240000.width]
    rw [hw_eq]
    simpa only [Complex.sub_re] using hre.trans hdrift
  have hsum_diff := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Nat.cast_sum] at hsum_diff
  have hdrift_sum : (∑ i : Fin MertensLeftZeros2001052.rows.length,
      bracketDriftUnits MertensLeftZeros2001052.rows[i.val]) =
      (MertensLeftZeros2001052.rows.map bracketDriftUnits).sum := by
    rw [← List.sum_ofFn, List.ofFn_getElem_eq_map]
  have hwave_eq : (∑ i : Fin MertensLeftZeros2001052.rows.length,
      (leftAmp ⟨i.val, by omega⟩ *
        Complex.exp (((leftGamma ⟨i.val, by omega⟩ * Real.log x : ℝ) : ℂ) * I)).re) =
      signedWave leftAmp leftGamma (Real.log x) := by
    unfold signedWave
    refine Finset.sum_bij (fun i _ => ⟨i.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, by cases j; rfl⟩)
      (fun _ _ => rfl)
  have hlenR : (MertensLeftZeros2001052.rows.length : ℝ) = 2001052 := by exact_mod_cast hlen_rows
  rw [hdrift_sum, total_left_drift_units, hwave_eq, hlenR] at hsum_diff
  have hsel' : (∑' z : MertensAdaptive.FixedBox.Low Cutoff1240000.screenHeight,
      tiltedTerm Cutoff1240000.width x z.val).re ≤
      (∑ i : Fin MertensLeftZeros2001052.rows.length,
        (pairedValue Cutoff1240000.width (Real.log x) (MertensLeftZeros2001052.certified.ordinate i)).re) + 14 / 500 := by
    simpa only [Complex.re_sum] using hsel
  norm_num at hsum_diff hsel' ⊢
  linarith only [hsel', hsum_diff]

/-- Full left-regime Chebyshev bound on `[10^12, 4×10^13]` under ordinary RH. -/
public theorem leftCertified (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 10 ^ 12 ≤ x) (hu : x ≤ 40000000000000) :
    x - Chebyshev.psi x ≤ 2964e-9 * x + 0.83865 * Real.sqrt x := by
  have hxpos : 0 < x := by linarith only [hx]
  have hlow := low_sum_le_signedWave_add hRH hx hu
  set u : ℝ := Real.log x with hu_def
  have hu_lo : (27.284448 : ℝ) ≤ u := by
    refine le_trans ?_ (Real.log_le_log (by positivity) hx)
    exact log_ge_dyadic 40 (by norm_num) (by norm_num [abs_le])
      (by norm_num [Finset.sum_range_succ])
  have hu_hi : u ≤ (31.321769 : ℝ) := by
    refine le_trans (Real.log_le_log hxpos hu) ?_
    exact log_le_dyadic 45 (by norm_num) (by norm_num [abs_le])
      (by norm_num [Finset.sum_range_succ])
  let u1 : ℝ := (32655542729125067743 : ℝ) / (scale : ℝ) + ((1046922 : ℝ) - (523461 : ℝ)) / (2 ^ 20 : ℕ)
  let u2 : ℝ := (33806646723783898454 : ℝ) / (scale : ℝ) + ((0 : ℝ) - (523405 : ℝ)) / (2 ^ 20 : ℕ)
  by_cases h0 : u ≤ 27.977594
  · -- Band 0: x ≥ 10^12, lowRoot = 1000000
    have hw := Band0Certified.band0_signedWave_upper hu_lo h0
    exact psi_bound_of_direct_screen_at hRH hx (W := 0.72) (by norm_num : (0 : ℝ) < 1000000)
      ((by norm_num : (1000000 : ℝ) ^ 2 ≤ 10 ^ 12).trans hx)
      (by linarith only [hlow, hw]) (by norm_num)
  · by_cases h1a : u ≤ 28.324168
    · -- Band 1 sub1: u ≥ 27.977594 => x ≥ 1189000^2
      have h0' : 27.977594 ≤ u := le_of_not_ge h0
      have hlr : (1189000 : ℝ) ^ 2 ≤ x := by
        have h1 : Real.log ((1189000 : ℝ) ^ 2) ≤ 27.977594 :=
          log_le_dyadic 40 (by norm_num) (by norm_num [abs_le])
            (by norm_num [Finset.sum_range_succ])
        exact (Real.log_le_log_iff (by positivity) hxpos).mp (h1.trans h0')
      have hw := Band1Certified.band1_sub1_signedWave_upper (by linarith only [h0']) h1a
      exact psi_bound_of_direct_screen_at hRH hx (W := 0.95) (by norm_num : (0 : ℝ) < 1189000) hlr
        (by linarith only [hlow, hw]) (by norm_num)
    · by_cases h1b : u ≤ u1
      · -- Band 1 sub2: u ≥ 28.324168 => x ≥ 1413800^2
        have h1a' : 28.324168 ≤ u := le_of_not_ge h1a
        have hlr : (1413800 : ℝ) ^ 2 ≤ x := by
          have h1 : Real.log ((1413800 : ℝ) ^ 2) ≤ 28.324168 :=
            log_le_dyadic 41 (by norm_num) (by norm_num [abs_le])
              (by norm_num [Finset.sum_range_succ])
          exact (Real.log_le_log_iff (by positivity) hxpos).mp (h1.trans h1a')
        have hw := Band1Certified.band1_sub2_signedWave_upper h1a' h1b
        exact psi_bound_of_direct_screen_at hRH hx (W := 1.07) (by norm_num : (0 : ℝ) < 1413800) hlr
          (by linarith only [hlow, hw]) (by norm_num)
      · by_cases hgap : u ≤ u2
        · -- Bridge [u1, u2] using Band 1 raw FFT outputs at j = 1046922..1046982
          have h1b' : u1 ≤ u := le_of_not_ge h1b
          have hlr : (1814900 : ℝ) ^ 2 ≤ x := by
            have h1 : Real.log ((1814900 : ℝ) ^ 2) ≤ u1 := by
              have h2 := log_le_dyadic (y := (1814900 : ℝ) ^ 2) 42 (by norm_num) (by norm_num [abs_le])
                (by norm_num [Finset.sum_range_succ] : _ ≤ (28.8233 : ℝ))
              have h3 : (28.8233 : ℝ) ≤ u1 := by norm_num [u1, scale]
              exact h2.trans h3
            exact (Real.log_le_log_iff (by positivity) hxpos).mp (h1.trans h1b')
          have hw := Band1Bridge.band1_bridge_signedWave_upper h1b' hgap
          exact psi_bound_of_direct_screen_at hRH hx (W := 0.45) (by norm_num : (0 : ℝ) < 1814900) hlr
            (by linarith only [hlow, hw]) (by norm_num)
        · by_cases h2 : u ≤ 29.821748
          · -- Band 2: u ≥ u2 => x ≥ 1815000^2
            have hgap' : u2 ≤ u := le_of_not_ge hgap
            have hlr : (1815000 : ℝ) ^ 2 ≤ x := by
              have h1 : Real.log ((1815000 : ℝ) ^ 2) ≤ u2 := by
                have h2 := log_le_dyadic (y := (1815000 : ℝ) ^ 2) 42 (by norm_num) (by norm_num [abs_le])
                  (by norm_num [Finset.sum_range_succ] : _ ≤ (28.8234 : ℝ))
                have h3 : (28.8234 : ℝ) ≤ u2 := by norm_num [u2, scale]
                exact h2.trans h3
              exact (Real.log_le_log_iff (by positivity) hxpos).mp (h1.trans hgap')
            have hw := Band2Certified.band2_signedWave_upper hgap' h2
            exact psi_bound_of_direct_screen_at hRH hx (W := 1.03) (by norm_num : (0 : ℝ) < 1815000) hlr
              (by linarith only [hlow, hw]) (by norm_num)
          · by_cases h3 : u ≤ 30.820403
            · -- Band 3: u ≥ 29.821748 => x ≥ 2988000^2
              have h2' : 29.821748 ≤ u := le_of_not_ge h2
              have hlr : (2988000 : ℝ) ^ 2 ≤ x := by
                have h1 : Real.log ((2988000 : ℝ) ^ 2) ≤ 29.821748 :=
                  log_le_dyadic 43 (by norm_num) (by norm_num [abs_le])
                    (by norm_num [Finset.sum_range_succ])
                exact (Real.log_le_log_iff (by positivity) hxpos).mp (h1.trans h2')
              have hw := Band3Certified.band3_signedWave_upper (by linarith only [h2']) h3
              exact psi_bound_of_direct_screen_at hRH hx (W := 1.04) (by norm_num : (0 : ℝ) < 2988000) hlr
                (by linarith only [hlow, hw]) (by norm_num)
            · -- Band 4: u ≥ 30.820403 => x ≥ 4919000^2
              have h3' : 30.820403 ≤ u := le_of_not_ge h3
              have hlr : (4919000 : ℝ) ^ 2 ≤ x := by
                have h1 : Real.log ((4919000 : ℝ) ^ 2) ≤ 30.820403 :=
                  log_le_dyadic 45 (by norm_num) (by norm_num [abs_le])
                    (by norm_num [Finset.sum_range_succ])
                exact (Real.log_le_log_iff (by positivity) hxpos).mp (h1.trans h3')
              have hw := Band4Certified.band4_signedWave_upper (by linarith only [h3']) hu_hi
              exact psi_bound_of_direct_screen_at hRH hx (W := 1.25) (by norm_num : (0 : ℝ) < 4919000) hlr
                (by linarith only [hlow, hw]) (by norm_num)

#print axioms leftCertified

end MertensFullGrid.LeftCert
