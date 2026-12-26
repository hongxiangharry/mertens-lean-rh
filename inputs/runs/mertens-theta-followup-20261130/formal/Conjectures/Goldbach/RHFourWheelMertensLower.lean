import Mathlib
import Conjectures.Cuts.Taskc98e29c7c40440bfed306184
import Conjectures.Goldbach.ZetaTruncatedExplicitPsi


open Finset Filter MeasureTheory
open scoped Interval Topology


/-!
Adapted from `SchoenfeldRH.ZeroSum.Bound` in `Conjectures.Goldbach.RhSchoenfeldPsi`,
including Andrew V. Sutherland's upstream revision 0e52d7b1. This version
retains the logarithmic correction in the Poisson integral.
Copyright 2026 Andrew V. Sutherland.
Copyright (c) 2024 James Sundstrom. All rights reserved.
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Licensed under the Apache License, Version 2.0.
-/
namespace GoldbachMertensTight
open Complex SchoenfeldRH

open Filter
open scoped Topology

-- Trapezoidal enclosure adapted from the verified ZetaZeroCountExplicit module.
namespace SpectralGamma

private noncomputable def lower (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log n - (1 / 2) / n

private noncomputable def upper (n : ℕ) : ℝ :=
  lower n + (1 / 8) * ((1 : ℝ) / n) ^ 2

private lemma log_trapezoid (x : ℝ) (hx : 0 < x) :
    (1 / 2) / x + (1 / 2) / (x+1) - (1 / 8) * ((1/x)^2 - (1/(x+1))^2) ≤
      Real.log ((x+1)/x) ∧
    Real.log ((x+1)/x) ≤ (1 / 2) / x + (1 / 2) / (x+1) := by
  let t : ℝ := 1/(2*x+1)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hs : t < 1 := (div_lt_one (by positivity : 0 < 2*x+1)).2 (by linarith)
  have hid : (1+t)/(1-t) = (x+1)/x := by dsimp [t]; field_simp; ring
  have hL := Real.sum_range_le_log_div ht hs 1
  have hU := Real.log_div_le_sum_range_add ht hs 0
  rw [hid] at hL hU
  simp at hL hU
  have htpos : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr hs) (show 0 < 1+t by linarith)]
  have hid' : t/(1-t^2) = ((1/2)/x + (1/2)/(x+1))/2 := by
    apply (div_eq_iff htpos.ne').2
    dsimp [t]
    field_simp
    ring
  constructor
  · apply le_trans (b := 2*t)
    · dsimp [t]
      field_simp
      nlinarith
    · linarith only [hL]
  · rw [hid'] at hU
    linarith only [hU]

private lemma steps (n : ℕ) (hn : 0 < n) :
    lower n ≤ lower (n+1) ∧ upper (n+1) ≤ upper n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨h₁,h₂⟩ := log_trapezoid (n : ℝ) hnR
  rw [Real.log_div (by positivity) hnR.ne'] at h₁ h₂
  simp only [upper, lower, harmonic_succ]
  push_cast
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

private theorem enclosure (N : ℕ) (hN : 0 < N) :
    lower N ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ upper N := by
  have hL : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => (harmonic n : ℝ) - Real.log n - (1/2)/n) _ _
    simpa only [sub_zero] using Real.tendsto_harmonic_sub_log.sub
      (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ))
  have hU : Tendsto upper atTop (𝓝 Real.eulerMascheroniConstant) := by
    change Tendsto (fun n : ℕ => lower n + 1/8*((1:ℝ)/n)^2) _ _
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] using hL.add ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2 |>.const_mul (1/8 : ℝ))
  have hb : ∀ k, N ≤ k → lower N ≤ lower k ∧ upper k ≤ upper N := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ k hk ih =>
      have h := steps k (hN.trans_le hk)
      exact ⟨ih.1.trans h.1, h.2.trans ih.2⟩
  constructor
  · apply ge_of_tendsto hL
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).1
  · apply le_of_tendsto hU
    filter_upwards [eventually_ge_atTop N] with k hk using (hb k hk).2

private theorem upper128 : Real.eulerMascheroniConstant ≤ (0.577219 : ℝ) := by
  have hu := (enclosure 128 (by decide)).2
  have hh : harmonic 128 = (72552921080947538317446905633815133414572988188576608701 / 13353756090997411579403749204440236542538872688049072000 : ℚ) := by decide +kernel
  have hl : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    convert Real.log_pow (2 : ℝ) 7 using 1; norm_num
  norm_num only [upper, lower, Nat.cast_ofNat] at hu
  rw [hh, hl] at hu
  norm_num at hu
  linarith only [hu, Real.log_two_gt_d9]

end SpectralGamma

private theorem spectralMass_bound : 2 * xiConst ≤ 0.0462 := by
  have hpi := Real.log_le_log (by norm_num : 0 < (3.141592 : ℝ) / 2)
    (div_le_div_of_nonneg_right Real.pi_gt_d6.le (by norm_num : (0 : ℝ) ≤ 2))
  have hl := Real.sum_range_le_log_div (by norm_num : 0 ≤ (142699 / 642699 : ℝ)) (by norm_num : (142699 / 642699 : ℝ) < 1) 5
  rw [show (1 + (142699/642699 : ℝ)) / (1 - 142699/642699) = 3.141592 / 2 by norm_num] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hlog : Real.log (4 * Real.pi) = 3 * Real.log 2 + Real.log (Real.pi / 2) := by
    rw [show 4 * Real.pi = 2^3 * (Real.pi / 2) by ring, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  unfold xiConst
  rw [hlog]
  linarith only [SpectralGamma.upper128, Real.log_two_gt_d9, hpi, hl]

private theorem digamma_re_log_gap {x : ℝ} (hx : 1 < x) :
    deriv Real.Gamma x / Real.Gamma x ≤ Real.log x - 1 / (2*x) := by
  let d (v : ℝ) := deriv Real.Gamma v / Real.Gamma v
  let D (v : ℝ) := d v - Real.log v + (1/2)/v
  have hstep (v : ℝ) (hv : 1 < v) : D v ≤ D (v+1) := by
    have hv0 : 0 < v := by linarith
    have h := Complex.digamma_apply_add_one (v : ℂ) (P4.re_ne_neg_nat (by simpa using hv0))
    rw [show (v : ℂ) + 1 = ((v+1 : ℝ) : ℂ) by push_cast; rfl, P4.digamma_ofReal_eq (by linarith : 0 < v+1),
      P4.digamma_ofReal_eq hv0] at h
    have e := congrArg Complex.re h
    simp only [Complex.ofReal_re, Complex.add_re, ← Complex.ofReal_inv] at e
    have ht := (SpectralGamma.log_trapezoid v hv0).2
    rw [Real.log_div (by positivity) hv0.ne'] at ht
    unfold D d
    rw [e]
    rw [← one_div v, show 1/v = (1/2)/v + (1/2)/v by ring]
    linarith only [ht]
  have hind : ∀ n : ℕ, D x ≤ D (x+n) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      simpa only [Nat.cast_succ, ← add_assoc] using ih.trans (hstep (x+k) (by linarith only [hx, Nat.cast_nonneg (α := ℝ) k]))
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt ((1/2 : ℝ)/ε)
  have hxn : 1 < x + (n : ℝ) := by linarith only [hx, Nat.cast_nonneg (α := ℝ) n]
  have hε' : (1/2 : ℝ) / (x+n) ≤ ε := by
    apply (div_le_iff₀ (by linarith : 0 < x+n)).mpr
    have hh := (div_lt_iff₀ hε).mp hn
    nlinarith only [hh, mul_nonneg hε.le (show 0 ≤ x by linarith)]
  have h := hind n
  unfold D d at h
  have hb := (P4.bounds hxn).2
  have e : 1 / (2*x) = (1/2)/x := by ring
  rw [e]
  linarith only [h, hε', hb]

private lemma p9_re_LSeries_vonMangoldt_nonneg (x : ℝ) :
    0 ≤ (LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (x : ℂ)).re := by
  open scoped ComplexOrder in
  have h : 0 ≤ LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) (x : ℂ) := by
    unfold LSeries
    refine tsum_nonneg fun n => LSeries.term_nonneg ?_ x
    exact Complex.zero_le_real.mpr ArithmeticFunction.vonMangoldt_nonneg
  exact (Complex.nonneg_iff.mp h).1

private theorem re_logDeriv_sharp {β : ℝ} (hβ : 9 ≤ β) :
    (deriv riemannXi ((β + 1 / 2 : ℝ) : ℂ) / riemannXi ((β + 1 / 2 : ℝ) : ℂ)).re
      ≤ Real.log (β / (2 * Real.pi)) / 2 + 1.783 / β := by
  set s : ℂ := ((β + 1 / 2 : ℝ) : ℂ) with hs_def
  have hs : 1 < s.re := by rw [hs_def, Complex.ofReal_re]; linarith
  have key := logDeriv_riemannZeta_eq hs
  have hL := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  set L := LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) s with hL_def
  have hLnn : 0 ≤ L.re := p9_re_LSeries_vonMangoldt_nonneg (β + 1 / 2)
  have hxpos : 0 < (β + 1 / 2) / 2 := by linarith
  have hhalf : s / 2 = (((β + 1 / 2) / 2 : ℝ) : ℂ) := by rw [hs_def]; push_cast; ring
  set d : ℝ := deriv Real.Gamma ((β + 1 / 2) / 2) / Real.Gamma ((β + 1 / 2) / 2) with hd_def
  have hψ : Complex.digamma (s / 2) = (d : ℂ) := by
    rw [hhalf]; exact P4.digamma_ofReal_eq hxpos
  have hξ : deriv riemannXi s / riemannXi s = -L +
      ((1 / (β + 1 / 2) + 1 / (β - 1 / 2) - 1 / 2 * Real.log Real.pi
        + 1 / 2 * d : ℝ) : ℂ) := by
    have e : deriv riemannXi s / riemannXi s = -L + 1 / s + 1 / (s - 1) +
        (-(1 / 2) * (Real.log Real.pi : ℂ) + 1 / 2 * Complex.digamma (s / 2)) := by
      linear_combination (-1 : ℂ) * key + hL
    rw [e, hψ, hs_def]
    push_cast
    ring_nf
  rw [hξ, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  have hψle : d ≤ Real.log ((β + 1 / 2) / 2) - 1 / (2 * ((β + 1/2)/2)) := digamma_re_log_gap (by linarith)
  have hb : 0 < β := by linarith
  have hpi := Real.pi_pos
  have hlog1 : Real.log ((β + 1 / 2) / 2) = Real.log (β + 1 / 2) - Real.log 2 :=
    Real.log_div (by linarith) (by norm_num)
  have hlog2 : Real.log (β / (2 * Real.pi)) = Real.log β - (Real.log 2 + Real.log Real.pi) := by
    rw [Real.log_div hb.ne' (by positivity), Real.log_mul (by norm_num) hpi.ne']
  have hlog3 : Real.log ((β + 1 / 2) / β) = Real.log (β + 1 / 2) - Real.log β :=
    Real.log_div (by linarith) hb.ne'
  have hlog4 : Real.log ((β + 1 / 2) / β) ≤ (β + 1 / 2) / β - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hfrac : (β + 1 / 2) / β - 1 = 1 / (2 * β) := by field_simp; ring
  have hsub : 0 < β - 1/2 := by linarith
  have hrat : 1/(β+1/2) + 1/(β-1/2) + 1/(4*β) - 1/(2*(β+1/2)) ≤ 1.783 / β := by
    have hq : 0 < β*2-1 := by linarith
    field_simp
    nlinarith only [hβ, sq_nonneg (β-9)]
  have he : (1/2) * (1 / (2 * ((β+1/2)/2))) = 1/(2*(β+1/2)) := by field_simp

  have h4 : 1 / (2 * β) / 2 = 1 / (4 * β) := by field_simp; ring
  nlinarith [hψle, hlog1, hlog2, hlog3, hlog4, hfrac, hrat, h4, he]

private theorem sum_poisson_tight (hRH : RiemannHypothesis) {u : ℝ} (hu : 9 ≤ u)
    (S : Finset {ρ : ℂ // riemannXi ρ = 0}) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (u / (u^2 + (ρ : ℂ).im^2))
      ≤ Real.log (u/(2*Real.pi)) / 2 + 1.783 / u := by
  have hu0 : 0 < u := by linarith
  refine (sum_le_hasSum S (fun ρ _ => ?_) (hasSum_poisson hRH hu0)).trans (re_logDeriv_sharp hu)
  exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg hu0.le (by positivity))

private theorem sum_deriv_sharp (hRH : RiemannHypothesis) {B : ℝ} (hB : 50 ≤ B)
    (S : Finset {ρ : ℂ // riemannXi ρ = 0}) {t : ℝ} (ht1 : 5 / B ≤ t) (ht2 : t ≤ 1) :
    ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
        (2 * (1 + t ^ 2) / (‖(ρ : ℂ)‖ ^ 2 * (1 - t ^ 2) ^ 2
          + 4 * ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ ^ 2 * t ^ 2))
      ≤ Real.log (B * t / Real.pi) / (2 * B * t) + 1.783 / (2 * B ^ 2) * (1 + 1 / t ^ 2) - (0.48*t - 0.16*t^3) / B := by
  have hB0 : 0 < B := by linarith
  have hpi := Real.pi_pos
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht1
  have hBt : 5 ≤ B * t := by
    have := mul_le_mul_of_nonneg_left ht1 hB0.le
    rwa [mul_div_cancel₀ _ hB0.ne'] at this
  set u : ℝ := 2 * B * t / (1 + t ^ 2) with hu
  have hu3 : 5 / 2 ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]
    nlinarith
  have hu0 : 0 < u := by linarith
  have hu9 : 9 ≤ u := by
    rw [hu, le_div_iff₀ (by positivity)]
    by_cases ht' : t ≤ 1/3
    · have hsq : t^2 ≤ 1/9 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht') (show 0 ≤ 1/3+t by linarith)]
      nlinarith only [hsq, hBt]
    · have hBT := mul_le_mul_of_nonneg_right hB ht0.le
      have hsq : t^2 ≤ 1 := by nlinarith only [mul_nonneg (sub_nonneg.mpr ht2) (show 0 ≤ 1+t by linarith)]
      nlinarith only [hsq, hBT, not_le.mp ht']
  have hS := sum_poisson_tight hRH hu9 S
  
  have hterm : ∀ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
        (2 * (1 + t ^ 2) / (‖(ρ : ℂ)‖ ^ 2 * (1 - t ^ 2) ^ 2
          + 4 * ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ ^ 2 * t ^ 2))
      ≤ 1 / (B * t) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (u / (u ^ 2 + (ρ : ℂ).im ^ 2))) := by
    intro ρ _
    have hρ := riemannXi_zero_re_of_RH hRH ρ.2
    rw [norm_sq_of_re_eq_half hρ, norm_sq_shift_sub hρ B]
    set γ := (ρ : ℂ).im
    have e : 1 / (B * t) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) * (u / (u ^ 2 + γ ^ 2)))
        = (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          (2 * (1 + t ^ 2) / (γ ^ 2 * (1 + t ^ 2) ^ 2 + 4 * B ^ 2 * t ^ 2)) := by
      have h1 : 0 < u ^ 2 + γ ^ 2 := by positivity
      have h2 : 0 < γ ^ 2 * (1 + t ^ 2) ^ 2 + 4 * B ^ 2 * t ^ 2 := by positivity
      have h3 : u ^ 2 + γ ^ 2 = (γ ^ 2 * (1 + t ^ 2) ^ 2 + 4 * B ^ 2 * t ^ 2) / (1 + t ^ 2) ^ 2 := by
        rw [hu]; field_simp; ring
      rw [h3, hu]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith [sq_nonneg (1 - t ^ 2)]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hBt0 : 0 < B * t := by positivity
  have h1 : 1 / (B * t) * ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
      (u / (u ^ 2 + (ρ : ℂ).im ^ 2)) ≤ 1 / (B * t) * (Real.log (u / (2 * Real.pi)) / 2 + 1.783 / u) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  refine h1.trans ?_
  have hformula : u / (2 * Real.pi) = B * t / Real.pi / (1 + t^2) := by
    rw [hu]; field_simp
  have hcorr : 0.96*t^2 - 0.32*t^4 ≤ Real.log (1 + t^2) := by
    refine le_trans ?_ (Real.le_log_one_add_of_nonneg (sq_nonneg t))
    rw [le_div_iff₀ (by positivity : 0 < t^2 + 2)]
    nlinarith only [mul_nonneg (sq_nonneg (t^2 - 0.5)) (sq_nonneg t)]
  have hlog : Real.log (u / (2 * Real.pi)) ≤ Real.log (B * t / Real.pi) - (0.96*t^2 - 0.32*t^4) := by
    rw [hformula, Real.log_div (by positivity) (by positivity)]
    linarith only [hcorr]
  have e2 : 1 / (B * t) * (1.783 / u) = 1.783 / (2 * B ^ 2) * (1 + 1 / t ^ 2) := by
    rw [hu]; field_simp; ring
  have e3 : 1 / (B * t) * (Real.log (u / (2 * Real.pi)) / 2)
      ≤ Real.log (B * t / Real.pi) / (2 * B * t) - (0.48*t - 0.16*t^3)/B := by
    calc
      _ ≤ (1 / (B*t)) * ((Real.log (B*t/Real.pi)-(0.96*t^2 - 0.32*t^4))/2) := by gcongr
      _ = _ := by field_simp; ring
  rw [mul_add, e2]
  linarith

private noncomputable def p (B t : ℝ) := psiAux B (1.783) t - (0.24*t^2 - 0.04*t^4)/B

private theorem p_deriv {B t : ℝ} (hB : 0 < B) (ht : 0 < t) :
    HasDerivAt (p B) (Real.log (B*t/Real.pi)/(2*B*t) + 1.783/(2*B^2)*(1 + 1/t^2) - (0.48*t - 0.16*t^3)/B) t := by
  have hpow : HasDerivAt (fun u : ℝ => (0.24*u^2-0.04*u^4)/B) ((0.48*t-0.16*t^3)/B) t := by
    convert ((((hasDerivAt_id' t).fun_pow 2).const_mul 0.24).fun_sub (((hasDerivAt_id' t).fun_pow 4).const_mul 0.04)).div_const B using 1; simp; ring
  exact (hasDerivAt_psiAux (C := (1.783 : ℝ)) hB ht).fun_sub hpow

private theorem finite_zeroSum_sharp (hRH : RiemannHypothesis) {B : ℝ} (hB : 50 ≤ B)
    (S : Finset {ρ : ℂ // riemannXi ρ = 0}) :
    Real.pi / 2 * ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) /
        (‖(ρ : ℂ)‖ * ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖)
      ≤ 2 * (5 / B) / (1 - (5 / B) ^ 2) * (0.0462) + (p B 1 - p B (5 / B)) := by
  have hB0 : 0 < B := by linarith
  set t₁ : ℝ := 5 / B with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  have ht₁1 : t₁ < 1 := by rw [ht₁, div_lt_one hB0]; linarith
  have ht₁sq : 0 < 1 - t₁ ^ 2 := by nlinarith
  have hPpos : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0}, 0 < ‖(ρ : ℂ)‖ := fun ρ =>
    norm_pos_iff.2 (riemannXi_zero_ne_zero ρ.2)
  have hQpos : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0}, 0 < ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ := fun ρ => by
    have h := norm_sq_shift_sub (riemannXi_zero_re_of_RH hRH ρ.2) B
    have : 0 < ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ ^ 2 := by rw [h]; positivity
    have hne : ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ ≠ 0 := fun h0 => by rw [h0] at this; norm_num at this
    exact lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
  
  set F : ℝ → ℝ := fun t => p B t - ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
    gAux ‖(ρ : ℂ)‖ ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ t with hF
  have hFd : ∀ t : ℝ, 0 < t → HasDerivAt F
      ((Real.log (B * t / Real.pi) / (2 * B * t) + 1.783 / (2 * B ^ 2) * (1 + 1 / t ^ 2) - (0.48*t - 0.16*t^3)/B)
        - ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
        (2 * (1 + t ^ 2) / (‖(ρ : ℂ)‖ ^ 2 * (1 - t ^ 2) ^ 2
          + 4 * ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ ^ 2 * t ^ 2))) t := by
    intro t ht
    exact (p_deriv hB0 ht).sub
      (HasDerivAt.fun_sum fun ρ _ => (hasDerivAt_gAux (hPpos ρ) (hQpos ρ) ht).const_mul _)
  have hmono : MonotoneOn F (Set.Icc t₁ 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => ?_)
    · exact (hFd t (lt_of_lt_of_le ht₁0 ht.1)).continuousAt.continuousWithinAt
    · rw [interior_Icc] at ht
      exact (hFd t (lt_trans ht₁0 ht.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      rw [(hFd t (lt_trans ht₁0 ht.1)).deriv, sub_nonneg]
      exact sum_deriv_sharp hRH hB S ht.1.le ht.2.le
  have hF1 := hmono (Set.left_mem_Icc.mpr ht₁1.le) (Set.right_mem_Icc.mpr ht₁1.le) ht₁1.le
  simp only [hF, gAux_one, mul_zero, Finset.sum_const_zero, sub_zero] at hF1
  
  have hterm : ∀ ρ ∈ S, Real.pi / 2 * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) /
        (‖(ρ : ℂ)‖ * ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖))
      ≤ 2 * t₁ / (1 - t₁ ^ 2) * ((analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2)
        - (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) *
          gAux ‖(ρ : ℂ)‖ ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖ t₁ := by
    intro ρ _
    have hP := hPpos ρ
    have hQ := hQpos ρ
    set P := ‖(ρ : ℂ)‖
    set Q := ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖
    set m : ℝ := (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    set x : ℝ := P * (1 - t₁ ^ 2) / (2 * Q * t₁) with hx
    have hx0 : 0 < x := by positivity
    have h1 : Real.pi / 2 - Real.arctan x ≤ x⁻¹ := by
      rw [← Real.arctan_inv_of_pos hx0]
      exact Real.arctan_le_self (by positivity)
    have h2 : Real.pi / 2 * (m / (P * Q)) = m / (P * Q) * (Real.pi / 2 - Real.arctan x)
        - m * gAux P Q t₁ := by
      rw [gAux, ← hx]; ring
    have h3 : m / (P * Q) * x⁻¹ = 2 * t₁ / (1 - t₁ ^ 2) * (m / P ^ 2) := by
      rw [hx]; field_simp
    rw [h2, ← h3]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ m / (P * Q) by positivity)
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum : ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) / ‖(ρ : ℂ)‖ ^ 2 ≤ 0.0462 :=
    ((summable_zero_inv_norm_sq hRH).sum_le_tsum S (fun ρ _ => by positivity)).trans
      (by rw [(hasSum_zero_inv_norm_sq hRH).tsum_eq]; exact spectralMass_bound)
  have := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 * t₁ / (1 - t₁ ^ 2) by positivity)
  linarith

theorem zeroSum_sharp (hRH : RiemannHypothesis) (B : ℝ) (hBig : 1000 ≤ B) :
    B * zeroSumW B ≤ Real.log (B / Real.pi) ^ 2 / (2 * Real.pi) + 0.2462 := by
  have hB : 50 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_d2
  have key : zeroSumW B ≤ (Real.log (B / Real.pi) ^ 2 / (2 * Real.pi) + 0.2462) / B := by
    refine Real.tsum_le_of_sum_le (fun ρ => zeroSumW_term_nonneg B ρ) fun S => ?_
    have h := finite_zeroSum_sharp hRH hB S
    set T := ∑ ρ ∈ S, (analyticOrderNatAt riemannXi (ρ : ℂ) : ℝ) /
        (‖(ρ : ℂ)‖ * ‖((B : ℂ) + 1 / 2) - (ρ : ℂ)‖)
    set L := Real.log (B / Real.pi)
    
    have hx0 : 0 < 5 / B := by positivity
    have hx1 : 5 / B ≤ 5 / 1000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hBig
    have hxB : 5 / B * B = 5 := div_mul_cancel₀ _ hB0.ne'
    have hx2 : (5 / B) ^ 2 ≤ 25 / 1000000 := by nlinarith
    have hd : 0 < 1 - (5 / B) ^ 2 := by linarith
    have h1 : 2 * (5 / B) / (1 - (5 / B) ^ 2) * 0.0462 ≤ 0.462012 / B := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hd hB0,
        show 2 * (5 / B) * 0.0462 * B = 0.0924 * (5/B * B) by ring, hxB]
      linarith
    have hlogLow : (0.464 : ℝ) ≤ Real.log (5 / Real.pi) := by
      have hl := Real.sum_range_le_log_div (by norm_num : 0 ≤ (13/57 : ℝ)) (by norm_num : (13/57 : ℝ) < 1) 2
      rw [show (1+(13/57 : ℝ))/(1-13/57) = 35/22 by norm_num] at hl
      norm_num [Finset.sum_range_succ] at hl
      have hpi5 : 35/22 ≤ (5 / Real.pi) := (le_div_iff₀ Real.pi_pos).mpr (by linarith only [Real.pi_lt_d6])
      linarith only [hl, Real.log_le_log (by norm_num : 0 < (35/22 : ℝ)) hpi5]
    have h2 : p B 1 - p B (5 / B) ≤ (L ^ 2 / 4 + 0.1783 - 0.19999 - 0.053824) / B := by
      unfold p psiAux
      rw [mul_one, mul_div_cancel₀ _ hB0.ne']
      have hsq : (0.053824 : ℝ) / B ≤ Real.log (5 / Real.pi)^2 / (4*B) := by
        rw [show Real.log (5/Real.pi)^2 /(4*B) = (Real.log (5/Real.pi)^2 / 4) / B by ring]
        apply div_le_div_of_nonneg_right _ hB0.le
        nlinarith only [sq_nonneg (Real.log (5 / Real.pi)-0.464), hlogLow]
      have e : 1.783 / (2 * B ^ 2) * (1 - 1⁻¹) - 1.783 / (2 * B ^ 2) * (5 / B - (5 / B)⁻¹)
          = 0.1783 / B - 4.4575 / B ^ 3 := by
        field_simp; ring
      have hp : 0 ≤ 4.4575 / B ^ 3 := by positivity
      have hc : 0.19999 / B ≤ (0.24*(1:ℝ)^2 - 0.04*1^4)/B - (0.24*(5/B)^2-0.04*(5/B)^4)/B := by
        rw [← sub_div]
        apply div_le_div_of_nonneg_right _ hB0.le
        nlinarith only [hx2, show 0 ≤ (5/B)^4 by positivity]
      rw [show (L^2/4 + 0.1783 - 0.19999 - 0.053824)/B = L^2/(4*B) + 0.1783/B - 0.19999/B - 0.053824/B by field_simp]
      linarith only [e, hp, hc, hsq]
    rw [le_div_iff₀ hB0]
    have h3 : Real.pi / 2 * T ≤ (L^2/4 + 0.38650) / B := by
      have h' := add_le_add h1 h2
      rw [← add_div] at h'
      exact (h.trans h').trans (div_le_div_of_nonneg_right (by linarith) hB0.le)
    rw [le_div_iff₀ hB0] at h3
    
    have h4 : T * B ≤ 2 / Real.pi * (L ^ 2 / 4 + 0.38650) := by
      rw [show T * B = 2 / Real.pi * (Real.pi / 2 * T * B) by field_simp]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : 2 / Real.pi * (L ^ 2 / 4 + 0.38650) ≤ L ^ 2 / (2 * Real.pi) + 0.2462 := by
      rw [show 2 / Real.pi * (L ^ 2 / 4 + 0.38650) = L ^ 2 / (2 * Real.pi) + 0.7730 / Real.pi by
        field_simp; ring]
      have : 0.7730 / Real.pi ≤ 0.2462 := by
        rw [div_le_iff₀ hpi]; linarith
      linarith
    linarith
  calc B * zeroSumW B
      ≤ B * ((Real.log (B / Real.pi) ^ 2 / (2 * Real.pi) + 0.2462) / B) :=
        mul_le_mul_of_nonneg_left key hB0.le
    _ = Real.log (B / Real.pi) ^ 2 / (2 * Real.pi) + 0.2462 := by field_simp


end GoldbachMertensTight


namespace GoldbachMertensPointwiseTight

-- Bound the smoothing logarithm by log (2^15 * 5^2).
private theorem log_smoothing_le : Real.log ((2573591 + 1 / 2) / Real.pi) ≤ 13.616084 := by
  have harg : (2573591 + 1 / 2) / Real.pi ≤ (2:ℝ)^15 * 5^2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d6]
  have h := Real.log_le_log (show 0 < (2573591 + 1 / 2) / Real.pi by positivity) harg
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9, Real.log_five_lt_d9]

private theorem smoothing_spectral_bound (hRH : RiemannHypothesis) :
    2573591 * SchoenfeldRH.zeroSumW (2573591 + 1 / 2) ≤ 29.7532 := by
  let b : ℝ := 2573591 + 1 / 2
  have h := GoldbachMertensTight.zeroSum_sharp hRH b (by norm_num [b])
  have hlog0 : 0 ≤ Real.log (b / Real.pi) := Real.log_nonneg (by
    rw [le_div_iff₀ Real.pi_pos]; dsimp [b]; linarith only [Real.pi_lt_four])
  have hs := pow_le_pow_left₀ hlog0 log_smoothing_le 2
  have hfrac : Real.log (b / Real.pi)^2 / (2 * Real.pi) ≤ (13.616084 : ℝ)^2/(2*3.141592) := by
    exact (div_le_div_of_nonneg_right hs (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [Real.pi_gt_d6]))
  have hsmall : 2573591 * SchoenfeldRH.zeroSumW b ≤ b * SchoenfeldRH.zeroSumW b :=
    mul_le_mul_of_nonneg_right (by norm_num [b]) (SchoenfeldRH.zeroSumW_nonneg _)
  change _ * SchoenfeldRH.zeroSumW b ≤ _
  linarith only [hsmall, h, hfrac]

/-- A one-sided fixed-smoothing explicit formula under RH. No zero ordinates are used. -/
theorem psiLowerWithSmoothing (hRH : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    x - Chebyshev.psi x ≤ x / 2573592 + (√x + 1) * 29.7532 + 4 := by
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnx : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hpsi := Chebyshev.psi_eq_psi_coe_floor x
  have hp := SchoenfeldRH.sub_psi_le_of_RH hRH n hn 2573591 (by norm_num) (by
    intro k h
    have h' : (2573591 : ℕ) = 2 * k := by exact_mod_cast h
    omega)
  have hz := mul_le_mul_of_nonneg_left (smoothing_spectral_bound hRH)
    (show 0 ≤ √(n : ℝ) + 1 by positivity)
  have hroot : (√(n : ℝ) + 1) * (29.7532 : ℝ) ≤ (√x + 1) * 29.7532 := by
    gcongr
  rw [hpsi]
  linarith only [hp, hz, hroot, hnle, hnx]

/-- The fixed-smoothing estimate meets the Mertens-cut relative error budget. -/
theorem psiLowerRelative (hRH : RiemannHypothesis) {x : ℝ} (hx : 133500000000000 ≤ x) :
    x - Chebyshev.psi x ≤ 2964e-9 * x := by
  have hsm := psiLowerWithSmoothing hRH (by linarith : 2 ≤ x)
  have hx0 : 0 ≤ x := by linarith
  have hy : 11554220 ≤ √x := (Real.le_sqrt (by norm_num) hx0).2 (by linarith only [hx])
  have hx2 := Real.sq_sqrt hx0
  have hquad := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg x)
  nlinarith only [hsm, hy, hx2, hquad]

end GoldbachMertensPointwiseTight


namespace GoldbachMertensRootPointwise

open SchoenfeldRH

private theorem fixedBoth (hRH : RiemannHypothesis) {x k c : ℝ} (hx : 2 ≤ x) (hk : 2 < k)
    (he : ∀ m : ℕ, k ≠ 2 * m) (hc : 0 ≤ c)
    (hm : k * zeroSumW (k - 1/2) ≤ c) (hp : k * zeroSumW (k + 1/2) ≤ c) :
    |Chebyshev.psi x - x| ≤ x / (k-1) + (√x + 1) * c + 4 := by
  let n := ⌊x⌋₊
  have hn : 2 ≤ n := Nat.le_floor (by exact_mod_cast hx)
  have hnle : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hnx : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
  have hu := psi_sub_le_of_RH hRH n hn k hk
  have hl := sub_psi_le_of_RH hRH n hn k hk he
  have hnl : (n:ℝ)/(k+1) ≤ x/(k-1) := by gcongr <;> linarith
  have hnu : (n:ℝ)/(k-1) ≤ x/(k-1) := div_le_div_of_nonneg_right hnle (by linarith)
  have hsl := mul_le_mul_of_nonneg_left hp (show 0 ≤ √(n:ℝ) + 1 by positivity)
  have hsu := mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg (n:ℝ))
  have hsc : √(n:ℝ)*c ≤ √x*c := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hnle) hc
  rw [Chebyshev.psi_eq_psi_coe_floor x, abs_le]
  constructor <;> linarith only [hu, hl, hnl, hnu, hsl, hsu, hsc, hnx, hnle, hc]

private theorem rescale {x r d c e : ℝ} (hr : 0 < r) (hx : r^2 ≤ x) (hc : 0 ≤ c)
    (he : 1 / d + c / r + (c+4)/r^2 ≤ e) : x/d + (√x + 1)*c + 4 ≤ e*x := by
  have hx0 : 0 ≤ x := (sq_nonneg r).trans hx
  have hs := (Real.le_sqrt hr.le hx0).2 hx
  have hsdiv : √x ≤ x/r := by
    apply (le_div_iff₀ hr).2
    nlinarith only [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg x), Real.sq_sqrt hx0]
  have h1 : 1 ≤ x/r^2 := (le_div_iff₀ (by positivity)).2 (by simpa using hx)
  calc
    _ = x/d + c * √x + (c+4) * 1 := by ring
    _ ≤ x/d + c * (x/r) + (c+4)*(x/r^2) := by gcongr
    _ = (1 / d + c / r + (c+4)/r^2) * x := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right he hx0

private theorem fixedSpectral (hRH : RiemannHypothesis) {B k f L c : ℝ}
    (hB : 100 ≤ B) (hf : 0 ≤ f) (hk : k ≤ f*B) (hL : Real.log (B/Real.pi) ≤ L)
    (hc : f * (L^2 / (2*3.1415) + 0.45) ≤ c) : k*zeroSumW B ≤ c := by
  have h := SchoenfeldRH.zeroSumW_le_of_RH' hRH B (by linarith)
  have hlog0 : 0 ≤ Real.log (B/Real.pi) := Real.log_nonneg (by
    rw [le_div_iff₀ Real.pi_pos]; linarith only [hB, Real.pi_lt_four])
  have hfrac : Real.log (B/Real.pi)^2 / (2*Real.pi) ≤ L^2 / (2*3.1415) := by
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ hlog0 hL 2) (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [Real.pi_gt_d4]))
  calc
    _ ≤ (f*B)*zeroSumW B := mul_le_mul_of_nonneg_right hk (zeroSumW_nonneg _)
    _ = f*(B*zeroSumW B) := by ring
    _ ≤ f*(L^2 / (2*3.1415) + 0.45) := mul_le_mul_of_nonneg_left (by linarith only [h, hfrac]) hf
    _ ≤ _ := hc

private theorem at601 (hRH : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    |Chebyshev.psi x - x| ≤ x/600 + (√x + 1)*4.859 + 4 := by
  have hLog {B : ℝ} (hp : 0 < B) (hb : B ≤ 602) : Real.log (B/Real.pi) ≤ 5.26 := by
    have h := Real.log_le_log (div_pos hp Real.pi_pos)
      (show B/Real.pi ≤ 2^6 * 3 by rw [div_le_iff₀ Real.pi_pos]; linarith only [hb, Real.pi_gt_d4])
    rw [Real.log_mul (by positivity) (by norm_num), Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hspec {B : ℝ} (h : 600.5 ≤ B) (h' : B ≤ 602) : 601*zeroSumW B ≤ 4.859 :=
    fixedSpectral hRH (f := 1.001) (by linarith) (by norm_num) (by linarith)
      (hLog (by linarith) h') (by norm_num)
  have he (m : ℕ) : (601 : ℝ) ≠ 2*m := by
    intro hh
    have hn : (601 : ℕ) = 2*m := by exact_mod_cast hh
    omega
  simpa only [show (601 : ℝ) - 1 = 600 by norm_num] using
    fixedBoth (k := 601) hRH hx (by norm_num) he (by norm_num) (hspec (by norm_num) (by norm_num))
      (hspec (by norm_num) (by norm_num))

private theorem at101 (hRH : RiemannHypothesis) {x : ℝ} (hx : 2 ≤ x) :
    |Chebyshev.psi x - x| ≤ x/100 + (√x + 1)*2.514 + 4 := by
  have hLog {B : ℝ} (hp : 0 < B) (hb : B ≤ 102) : Real.log (B/Real.pi) ≤ 3.59 := by
    have h := Real.log_le_log (div_pos hp Real.pi_pos)
      (show B/Real.pi ≤ (2*3)^2 by rw [div_le_iff₀ Real.pi_pos]; linarith only [hb, Real.pi_gt_d4])
    rw [Real.log_pow, Real.log_mul (by norm_num) (by norm_num)] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hspec {B : ℝ} (h : 100.5 ≤ B) (h' : B ≤ 102) : 101*zeroSumW B ≤ 2.514 :=
    fixedSpectral hRH (f := 1.005) (by linarith) (by norm_num) (by linarith)
      (hLog (by linarith) h') (by norm_num)
  have he (m : ℕ) : (101 : ℝ) ≠ 2*m := by
    intro hh
    have hn : (101 : ℕ) = 2*m := by exact_mod_cast hh
    omega
  simpa only [show (101 : ℝ) - 1 = 100 by norm_num] using
    fixedBoth (k := 101) hRH hx (by norm_num) he (by norm_num) (hspec (by norm_num) (by norm_num))
      (hspec (by norm_num) (by norm_num))

/-- Uniform two-sided estimates for the three root scales in the prime-power correction. -/
theorem psiAtMillion (hRH : RiemannHypothesis) {x : ℝ} (hx : 1000000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 0.00654*x :=
  (at601 hRH (by linarith)).trans (rescale (r := 1000) (by norm_num) (by linarith) (by norm_num) (by norm_num))

theorem psiAtTenThousand (hRH : RiemannHypothesis) {x : ℝ} (hx : 10000 ≤ x) :
    |Chebyshev.psi x - x| ≤ 0.0358*x :=
  (at101 hRH (by linarith)).trans (rescale (r := 100) (by norm_num) (by linarith) (by norm_num) (by norm_num))

theorem psiAt250 (hRH : RiemannHypothesis) {x : ℝ} (hx : 250 ≤ x) :
    |Chebyshev.psi x - x| ≤ 0.196*x :=
  (at101 hRH (by linarith)).trans (rescale (r := 15.8) (by norm_num) (by linarith) (by norm_num) (by norm_num))

end GoldbachMertensRootPointwise

namespace GoldbachMertensTight

open GoldbachMertensSum (theta w g)
open MertensLowerTransfer (mertensConstant primeSum strictSum)

private noncomputable def lowerMain (x : ℝ) : ℝ :=
  Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x

-- Bordignon, Johnston and Starichkova, arXiv:2207.09452v6, Lemma 17.
/-- The lower bound in the task, using the strictly truncated prime sum. -/
def StrictLowerBound (x : ℝ) : Prop := lowerMain x ≤ strictSum x

private theorem fromLemma17 {a : ℝ} (ha : (10 : ℝ)^12 ≤ a)
    (hLower : ∀ x : ℝ, a < x → lowerMain x ≤ primeSum x) :
    ∀ x : ℝ, a < x → StrictLowerBound x := by
  intro x hx₁
  change lowerMain x ≤ strictSum x
  have hxOne : 1 < x := lt_trans ((by norm_num : (1 : ℝ) < 10^12).trans_le ha) hx₁
  have hInner : ContinuousAt Real.log x := Real.continuousAt_log (by linarith : x ≠ 0)
  have hLog : 0 < Real.log x := Real.log_pos hxOne
  have hMain : ContinuousAt lowerMain x := by
    unfold lowerMain
    exact (((Real.continuousAt_log hLog.ne').comp hInner).add continuousAt_const).sub
      (continuousAt_const.div hInner hLog.ne')
  have hNear : ∀ᶠ y in 𝓝[<] x, y ∈ Set.Ioi a :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hx₁)
  apply le_of_tendsto (hMain.continuousWithinAt (s := Set.Iio x))
  filter_upwards [hNear, self_mem_nhdsWithin] with y hy hyx
  have hyLo : a < y := hy
  have hyHi : y < x := hyx
  refine (hLower y hyLo).trans ?_
  unfold primeSum strictSum
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpI, hpP⟩ := mem_filter.mp hp
    have hpY : (p : ℝ) ≤ y :=
      (Nat.le_floor_iff (by linarith [ha])).mp (mem_Ioc.mp hpI).2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_ceil.mpr (hpY.trans_lt hyHi)), hpP⟩
  · intros
    positivity

private theorem error_eq_split {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    Mertens.E₂p a = Mertens.E₂p b + (theta a - a) * w a - (theta b - b) * w b +
      ∫ t in a..b, (t - theta t) * g t := by
  have hf := Nat.floor_mono hab
  have hUnion : (Ioc 0 ⌊b⌋₊).filter Nat.Prime =
      (Ioc 0 ⌊a⌋₊).filter Nat.Prime ∪ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hf]
  have hd := (Ioc_disjoint_Ioc_of_le (le_refl ⌊a⌋₊)).mono
    (filter_subset Nat.Prime (Ioc 0 ⌊a⌋₊)) (filter_subset Nat.Prime (Ioc ⌊a⌋₊ ⌊b⌋₊))
  have hSum : primeSum b - primeSum a =
      ∑ p ∈ (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime, 1 / (p : ℝ) := by
    unfold primeSum
    rw [hUnion, sum_union hd]
    ring
  have hAbel := GoldbachMertensSum.abel_reciprocal_sum ha hab
  have hBaseline : b * w b - a * w a + (∫ t in a..b, t * g t) =
      Real.log (Real.log b) - Real.log (Real.log a) :=
    GoldbachMertensSmooth.baseline ha hab
  rw [← hSum] at hAbel
  have hIntegral : (∫ t in a..b, (t - theta t) * g t) =
      (∫ t in a..b, t * g t) - (∫ t in a..b, theta t * g t) := by
    simp only [sub_mul]
    exact intervalIntegral.integral_sub (GoldbachMertensSmooth.baseline_integrable ha hab)
      (GoldbachMertensSum.theta_mul_g_integrable ha hab)
  rw [hIntegral]
  change primeSum a - Real.log (Real.log a) - Mertens.M =
    primeSum b - Real.log (Real.log b) - Mertens.M + (theta a - a) * w a -
      (theta b - b) * w b + ((∫ t in a..b, t * g t) - (∫ t in a..b, theta t * g t))
  simp only [sub_mul]
  linarith only [hAbel, hBaseline]

private theorem theta_eq_chebyshev (t : ℝ) : theta t = Chebyshev.theta t := by
  rw [GoldbachMertensSum.theta, Chebyshev.theta_eq_sum_Icc]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩⟩

private theorem logTenLower : (2.3 : ℝ) ≤ Real.log 10 := by
  rw [Real.log_ten_eq]
  linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]

private theorem primePowers_le_of_root (hRH : RiemannHypothesis)
    {x c q : ℝ} (hx : (10 : ℝ)^12 ≤ x) (hq : 0 < q) (hq6 : q^6 ≤ x)
    (hRoot : Chebyshev.psi (√x) ≤ c * √x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (c + 1.0358 / q + 0.000301392) * √x := by
  have le_root_of_pow_le {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x)
      (n : ℕ) (hn : 0 < n) (h : a ^ n ≤ x) :
      a ≤ x ^ ((n : ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos ha hx (by exact_mod_cast hn)).2
    rwa [Real.rpow_natCast]

  have hxp : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hroot2 : x ^ (2 : ℝ)⁻¹ = √x := by rw [Real.sqrt_eq_rpow, one_div]
  have h3 : x ^ (3 : ℝ)⁻¹ ≤ √x / q := by
    have h6 : q ≤ x ^ (6 : ℝ)⁻¹ :=
      le_root_of_pow_le hq.le hxp.le 6 (by decide) hq6
    have hprod : x ^ (3 : ℝ)⁻¹ * x ^ (6 : ℝ)⁻¹ = √x := by
      rw [← Real.rpow_add hxp, ← hroot2]
      congr 1
      norm_num
    have hp := mul_le_mul_of_nonneg_left h6 (Real.rpow_nonneg hxp.le (3 : ℝ)⁻¹)
    rw [hprod] at hp
    exact (le_div_iff₀ hq).2 hp
  have h5 : x ^ (5 : ℝ)⁻¹ ≤ (0.000252 : ℝ) * √x := by
    have hp3 : (3970 : ℝ)^10 ≤ x^3 := by
      calc
        _ ≤ (((10 : ℝ)^12)^3) := by norm_num
        _ ≤ _ := by gcongr
    have h310 : (3970 : ℝ) ≤ x ^ (3 / 10 : ℝ) := by
      have hR := le_root_of_pow_le (by norm_num) (by positivity) 10 (by decide) hp3
      rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hxp.le] at hR
      norm_num at hR ⊢
      exact hR
    have hprod : x ^ (5 : ℝ)⁻¹ * x ^ (3 / 10 : ℝ) = √x := by
      rw [← Real.rpow_add hxp, ← hroot2]
      congr 1
      norm_num
    have hp := mul_le_mul_of_nonneg_left h310 (Real.rpow_nonneg hxp.le (5 : ℝ)⁻¹)
    rw [hprod] at hp
    linarith only [hp, Real.sqrt_nonneg x]

  have hz3 : 10000 ≤ x ^ (3 : ℝ)⁻¹ := le_root_of_pow_le (by norm_num) hxp.le 3 (by decide)
    ((by norm_num : (10000 : ℝ)^3 ≤ 10^12).trans hx)
  have hz5 : 250 ≤ x ^ (5 : ℝ)⁻¹ := le_root_of_pow_le (by norm_num) hxp.le 5 (by decide)
    ((by norm_num : (250 : ℝ)^5 ≤ 10^12).trans hx)
  have hPsi3 := (abs_le.mp (GoldbachMertensRootPointwise.psiAtTenThousand hRH hz3)).2
  have hPsi5 := (abs_le.mp (GoldbachMertensRootPointwise.psiAt250 hRH hz5)).2
  have hPowers := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  rw [hroot2] at hPowers
  have h3' := mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 1.0358)
  rw [show (c + 1.0358 / q + 0.000301392) * √x =
    c * √x + 1.0358 * (√x / q) + 0.000301392 * √x by ring]
  linarith only [h3', h5, hRoot, hPsi3, hPsi5, hPowers, Real.sqrt_nonneg x]


namespace RH

open Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit

-- The integrated Chebyshev function and its right derivative.
private noncomputable def psiIntegral (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (x - (n : ℝ)) * vonMangoldt n

private theorem count_eq_psi (x : ℝ) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldt n) = Chebyshev.psi x := by
  rw [Chebyshev.psi_eq_sum_Icc]
  apply Finset.sum_subset
  · exact Finset.Icc_subset_Icc_left (by omega)
  · intro n hn hn'
    rw [Finset.mem_Icc] at hn'
    have hnle := (Finset.mem_Icc.mp hn).2
    have hzero : n = 0 := by omega
    simp [hzero]

private theorem primitive_eq_max {x : ℝ} {N : ℕ} (hx : 0 ≤ x) (hN : ⌊x⌋₊ ≤ N) :
    psiIntegral x = ∑ n ∈ Finset.Icc 1 N, max (x - (n : ℝ)) 0 * vonMangoldt n := by
  unfold psiIntegral
  calc
    _ = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, max (x - (n : ℝ)) 0 * vonMangoldt n := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [max_eq_left]
      apply sub_nonneg.2
      exact (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hx)
    _ = _ := by
      apply Finset.sum_subset (Finset.Icc_subset_Icc_right hN)
      intro n hn hlo
      have hfloor : ⌊x⌋₊ < n := by
        rw [Finset.mem_Icc] at hlo
        have hn₁ := (Finset.mem_Icc.mp hn).1
        omega
      have hnx : x < (n : ℝ) := (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hfloor)
      rw [max_eq_right (by linarith only [hnx]), zero_mul]

open Filter Topology in
private theorem psiIntegral_continuousAt {x : ℝ} (hx : 0 < x) : ContinuousAt psiIntegral x := by
  let N := ⌊x⌋₊ + 1
  have hN : x < (N : ℝ) := Nat.lt_succ_floor x
  have hnear : psiIntegral =ᶠ[𝓝 x]
      (fun y : ℝ => ∑ n ∈ Finset.Icc 1 N, max (y - (n : ℝ)) 0 * vonMangoldt n) := by
    filter_upwards [lt_mem_nhds hx, gt_mem_nhds hN] with y hy hyv
    apply primitive_eq_max hy.le
    exact Nat.le_of_lt ((Nat.floor_lt hy.le).2 hyv)
  apply ContinuousAt.congr_of_eventuallyEq _ hnear
  apply Continuous.continuousAt
  apply continuous_finsetSum
  intro j hj
  fun_prop

open Filter Topology in
private theorem psiIntegral_hasRightDeriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivWithinAt psiIntegral (Chebyshev.psi x) (Set.Ioi x) x := by
  let N := ⌊x⌋₊
  let f (y : ℝ) := ∑ n ∈ Finset.Icc 1 N, (y - (n : ℝ)) * vonMangoldt n
  have hder : HasDerivAt f (Chebyshev.psi x) x := by
    rw [← count_eq_psi x]
    unfold f
    refine HasDerivAt.fun_sum (fun n _ => ?_)
    simpa using ((hasDerivAt_id' x).sub_const (n : ℝ)).mul_const (vonMangoldt n)
  have hnear : psiIntegral =ᶠ[𝓝[Set.Ioi x] x] f := by
    have hb := (gt_mem_nhds (Nat.lt_floor_add_one x)).filter_mono
      (nhdsWithin_le_nhds : 𝓝[Set.Ioi x] x ≤ 𝓝 x)
    filter_upwards [hb, self_mem_nhdsWithin] with y hyl hy
    have hy' : x < y := hy
    have hfloor : ⌊y⌋₊ = N := (Nat.floor_eq_iff (hx.trans hy'.le)).2
      ⟨(Nat.floor_le hx).trans hy'.le, hyl⟩
    simp [psiIntegral, f, hfloor]
  exact hder.hasDerivWithinAt.congr_of_eventuallyEq hnear rfl

private abbrev ZetaZero := {z : ℂ // 0 < z.re ∧ z.re < 1 ∧ riemannZeta z = 0}

private noncomputable def zeroEquiv : {z : ℂ // riemannXi z = 0} ≃ ZetaZero :=
  XiZetaOrder.zeroEquiv riemannXi (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    riemannXi_zero_re_mem

private noncomputable def zeroMass (z : ZetaZero) : ℝ :=
  (analyticOrderNatAt riemannZeta z.val : ℝ) / ‖z.val‖ ^ 2

private theorem zeroMass_hasSum (hRH : RiemannHypothesis) :
    HasSum zeroMass (2 * xiConst) := by
  refine (zeroEquiv.symm.hasSum_iff.2 (hasSum_zero_inv_norm_sq hRH)).congr_fun ?_
  intro z
  unfold zeroMass
  change (analyticOrderNatAt riemannZeta z.val : ℝ) / ‖z.val‖ ^ 2 =
    (analyticOrderNatAt riemannXi z.val : ℝ) / ‖z.val‖ ^ 2
  rw [XiZetaOrder.order_eq riemannXi (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    differentiable_riemannXi z.val ⟨z.property.1, z.property.2.1⟩]

private noncomputable def zeroTerm (x : ℝ) (z : ZetaZero) : ℂ :=
  (analyticOrderNatAt riemannZeta z.val : ℂ) * (x : ℂ) ^ (z.val + 1) /
    (z.val * (z.val + 1))

private theorem zeroTerm_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) (z : ZetaZero) :
    ‖zeroTerm x z‖ ≤ (x * √x) * zeroMass z := by
  have hre : z.val.re = 1 / 2 := riemannXi_zero_re_of_RH hRH (zeroEquiv.symm z).property
  have hpow : ‖(x : ℂ) ^ (z.val + 1)‖ = x * √x := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.add_re, Complex.one_re, hre,
      Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
  have hnorm : ‖z.val‖ ≤ ‖z.val + 1‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    rw [Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.one_re, Complex.one_im, add_zero, hre]
    linarith
  unfold zeroTerm zeroMass
  rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, hpow, ← mul_div_assoc, mul_comm (x * √x), pow_two]
  apply div_le_div_of_nonneg_left (by positivity) _ (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
  have hz : z.val ≠ 0 := by intro he; rw [he] at hre; norm_num at hre
  exact mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hz)

private noncomputable def spectralTerm (x : ℝ) (z : ZetaZero) : ℂ :=
  ((analyticOrderNatAt riemannZeta z.val : ℂ) / (z.val * (z.val + 1))) *
    ((x : ℂ) ^ (z.val - 1) / (z.val - 1))

private noncomputable def spectralPrimitive (x : ℝ) : ℂ := ∑' z, spectralTerm x z

private theorem spectralTerm_eq {x : ℝ} (hx : 0 < x) (z : ZetaZero) :
    spectralTerm x z = zeroTerm x z / (x : ℂ)^2 / (z.val - 1) := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have he : z.val - 1 = (z.val + 1) - (2 : ℕ) := by push_cast; ring
  unfold spectralTerm zeroTerm
  rw [he, Complex.cpow_sub _ _ hxc, Complex.cpow_natCast]
  push_cast
  ring

private theorem pairedMass_le (hRH : RiemannHypothesis) (z : ZetaZero)
    (hz : (25 : ℝ) / 6 ≤ ‖z.val‖) : 2 * zeroMass z ≤ 0.0462 := by
  classical
  have hXi : riemannXi z.val = 0 := (zeroEquiv.symm z).property
  let w : ZetaZero := zeroEquiv ⟨1 - z.val, by rw [riemannXi_one_sub, hXi]⟩
  have hw : w.val = 1 - z.val := rfl
  have hzw : z ≠ w := by
    intro h
    have he := congrArg Subtype.val h
    rw [hw] at he
    have hh : z.val = (1 / 2 : ℂ) := by linear_combination he / 2
    rw [hh] at hz
    norm_num at hz
  have hre : z.val.re = 1 / 2 := riemannXi_zero_re_of_RH hRH (zeroEquiv.symm z).property
  have hn : ‖w.val‖ = ‖z.val‖ := by
    rw [hw]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, hre]
    ring
  have hs : analyticOrderNatAt riemannXi z.val = analyticOrderNatAt riemannXi (1 - z.val) := by
    let f (v : ℂ) := 1 - v
    have hd : HasDerivAt f (-1) z.val := (hasDerivAt_id' z.val).const_sub 1
    have hA : AnalyticAt ℂ f z.val := analyticAt_const.sub analyticAt_id
    have hR := analyticOrderAt_comp_of_deriv_ne_zero (f := riemannXi) hA (show deriv f z.val ≠ 0 by rw [hd.deriv]; norm_num)
    have hf : riemannXi ∘ f = riemannXi := funext riemannXi_one_sub
    rw [hf] at hR
    exact congrArg ENat.toNat hR
  have transfer (j : ZetaZero) := XiZetaOrder.order_eq riemannXi (fun _ h0 h1 => riemannXi_eq_mul_completedRiemannZeta h0 h1)
    differentiable_riemannXi j.val ⟨j.property.1, j.property.2.1⟩
  have heq : zeroMass w = zeroMass z := by unfold zeroMass; rw [transfer w, transfer z, hn, hw, ← hs]
  have s := zeroMass_hasSum hRH
  have hsum := s.summable.sum_le_tsum {z,w} (fun a _ => (show 0 ≤ zeroMass a by unfold zeroMass; positivity))
  rw [s.tsum_eq] at hsum
  simp [hzw, heq] at hsum
  linarith only [hsum, spectralMass_bound]

private theorem spectralTerm_bound (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) (z : ZetaZero) :
    ‖spectralTerm x z‖ ≤ (0.152 / √x) * zeroMass z := by
  have hs := zeroMass_hasSum hRH
  have hm (j : ZetaZero) : 0 ≤ zeroMass j := by unfold zeroMass; positivity
  by_cases hzord : analyticOrderNatAt riemannZeta z.val = 0
  · simp [spectralTerm, hzord, zeroMass]
  have hord : (1 : ℝ) ≤ (analyticOrderNatAt riemannZeta z.val : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hzord
  have hre : z.val.re = 1 / 2 := riemannXi_zero_re_of_RH hRH (zeroEquiv.symm z).property
  have hz : z.val ≠ 0 := by intro he; rw [he] at hre; norm_num at hre
  have hn := norm_pos_iff.mpr hz
  have hm1 : zeroMass z ≤ (1 / 20 : ℝ) := (hs.summable.le_tsum z (fun i _ => hm i)).trans (by rw [hs.tsum_eq]; exact two_mul_xiConst_lt.le)
  unfold zeroMass at hm1
  have hsq := (div_le_iff₀ (sq_pos_of_pos hn)).mp hm1
  have hnorm : ‖z.val - 1‖ = ‖z.val‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, hre]
    ring
  have hlo : 1 ≤ 0.24 * ‖z.val‖ := by
    by_contra! h
    nlinarith only [hord, hsq, mul_pos (sub_pos.mpr h) (show 0 < 1 + 0.24 * ‖z.val‖ by positivity)]
  have hpair := pairedMass_le hRH z (by linarith only [hlo])
  have hm2 : zeroMass z ≤ 0.0231 := by linarith only [hpair]
  unfold zeroMass at hm2
  have hsq2 := (div_le_iff₀ (sq_pos_of_pos hn)).mp hm2
  have hlo' : 1 ≤ 0.152 * ‖z.val‖ := by
    by_contra! h
    nlinarith only [hord, hsq2, mul_pos (sub_pos.mpr h) (show 0 < 1 + 0.152 * ‖z.val‖ by positivity)]
  rw [spectralTerm_eq hx, norm_div, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, hnorm]
  rw [div_le_iff₀ hn, div_le_iff₀ (sq_pos_of_pos hx)]
  refine (zeroTerm_le hRH hx z).trans ?_
  have hroot := Real.sqrt_pos.2 hx
  have hcmp : 1 * ((x * √x) * zeroMass z) ≤ (0.152 * ‖z.val‖) * ((x * √x) * zeroMass z) := mul_le_mul_of_nonneg_right hlo' (mul_nonneg (mul_nonneg hx.le (Real.sqrt_nonneg x)) (hm z))
  rw [one_mul] at hcmp
  refine hcmp.trans_eq ?_
  field_simp [hroot.ne']
  ring_nf
  rw [Real.sq_sqrt hx.le]
  ring

private theorem spectralPrimitive_bound (hRH : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    ‖spectralPrimitive x‖ ≤ 0.0070224 / √x := by
  have hs := (zeroMass_hasSum hRH).mul_left (0.152 / √x)
  have hn := Summable.of_nonneg_of_le (fun z => norm_nonneg (spectralTerm x z))
    (spectralTerm_bound hRH hx) hs.summable
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_le_tsum (spectralTerm_bound hRH hx) hs.summable).trans
  rw [hs.tsum_eq]
  have h := mul_le_mul_of_nonneg_left spectralMass_bound (show 0 ≤ 0.152 / √x by positivity)
  exact h.trans_eq (by ring)

private theorem spectralTerm_hasDerivAt {x : ℝ} (hx : 0 < x) (z : ZetaZero) :
    HasDerivAt (fun y => spectralTerm y z) (zeroTerm x z / (x : ℂ)^3) x := by
  have hz1 : z.val - 2 ≠ -1 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.re_ofNat] at hr
    linarith only [z.property.2.1, hr]
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h := hasDerivAt_ofReal_cpow_const' hx.ne' hz1
  rw [show z.val - 2 + 1 = z.val - 1 by ring] at h
  apply (h.const_mul ((analyticOrderNatAt riemannZeta z.val : ℂ) / (z.val * (z.val + 1)))).congr_deriv
  unfold zeroTerm
  rw [show z.val - 2 = (z.val + 1) - (3 : ℕ) by push_cast; ring, Complex.cpow_sub _ _ hxc, Complex.cpow_natCast]
  ring

private theorem spectralPrimitive_hasDerivAt (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    HasDerivAt spectralPrimitive ((∑' z, zeroTerm x z) / (x : ℂ)^3) x := by
  have hx0 : 0 < x := by linarith
  have hs := zeroMass_hasSum hRH
  have hu := (hs.mul_left (0.152 / √x)).summable
  have hinit := Summable.of_norm_bounded hu (spectralTerm_bound hRH hx0)
  have h := hasDerivAt_tsum_of_isPreconnected hs.summable isOpen_Ioi (isPreconnected_Ioi (a := (1 : ℝ)))
    (g := fun z y => spectralTerm y z) (g' := fun z y => zeroTerm y z / (y : ℂ)^3)
    (fun z y hy => spectralTerm_hasDerivAt (zero_lt_one.trans hy) z) (fun z y hy => ?_) hx hinit hx
  · change HasDerivAt (fun y => ∑' z, spectralTerm y z) _ _
    rw [← tsum_div_const]
    exact h
  · have hy1 : 1 < y := hy
    have hy0 : 0 < y := by linarith
    have hroot : √y ≤ y := Real.sqrt_le_self_iff.mpr (Or.inr hy1.le)
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy0, div_le_iff₀ (pow_pos hy0 _)]
    refine (zeroTerm_le hRH hy0 z).trans ?_
    rw [mul_comm (zeroMass z)]
    apply mul_le_mul_of_nonneg_right _ (by unfold zeroMass; positivity)
    calc y * √y ≤ y*y := by gcongr
         _ ≤ y^3 := by nlinarith only [mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hy1.le)]

private theorem spectralPrimitive_re_hasDerivAt (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun t => (spectralPrimitive t).re) ((∑' z, zeroTerm x z).re / x^3) x := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (spectralPrimitive_hasDerivAt hRH hx)
  simpa only [Function.comp_def, Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.div_ofReal_re] using h


private noncomputable def psiErrorPrimitive (x : ℝ) : ℝ := psiIntegral x - x ^ 2 / 2

private theorem psiErrorPrimitive_bound (hRH : RiemannHypothesis)
    {x : ℝ} (hx : (10 : ℝ)^12 ≤ x) :
    |psiErrorPrimitive x| ≤ 0.046204 * (x * √x) := by
  have hx2 : (2 : ℝ) ≤ x := (by norm_num : (2 : ℝ) ≤ 10^12).trans hx
  have hx0 : 0 < x := by linarith
  have hs := (zeroMass_hasSum hRH).mul_left (x * √x)
  have hsm : Summable (fun z => ‖zeroTerm x z‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (zeroTerm_le hRH hx0) hs.summable
  have hZ : ‖∑' z, zeroTerm x z‖ ≤ (x * √x) * 0.0462 := by
    calc
      _ ≤ ∑' z, ‖zeroTerm x z‖ := norm_tsum_le_tsum_norm hsm
      _ ≤ (x * √x) * (2 * xiConst) := by
        rw [← hs.tsum_eq]
        exact hsm.tsum_le_tsum (zeroTerm_le hRH hx0) hs.summable
      _ ≤ _ := mul_le_mul_of_nonneg_left spectralMass_bound (by positivity)
  have h := (GoldbachRealPsi.first_premise x hx2).2
  change ‖(psiIntegral x : ℂ) - (((x^2/2 : ℝ) : ℂ) - ∑' z, zeroTerm x z)‖ ≤ 4 * x at h
  have hE : |psiErrorPrimitive x| ≤ 4 * x + (x * √x) * 0.0462 := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    rw [psiErrorPrimitive, Complex.ofReal_sub]
    have hr : ((psiIntegral x : ℂ) - ((x^2/2 : ℝ) : ℂ)) =
        ((psiIntegral x : ℂ) - (((x^2/2 : ℝ) : ℂ) - ∑' z, zeroTerm x z)) -
          ∑' z, zeroTerm x z := by ring
    rw [hr]
    exact (norm_sub_le _ _).trans (add_le_add h hZ)
  have hsqrt : 1000000 ≤ √x := by
    rw [Real.le_sqrt (by norm_num) hx0.le]
    exact (by norm_num : (1000000 : ℝ)^2 ≤ 10^12).trans hx
  exact hE.trans (by nlinarith only [mul_le_mul_of_nonneg_left hsqrt hx0.le, hx0.le])

private theorem log_at_least_27 {x : ℝ} (hx : (10 : ℝ)^12 ≤ x) : 27 ≤ Real.log x := by
  have h := Real.log_le_log (by positivity : 0 < (10 : ℝ)^12) hx
  rw [Real.log_pow] at h
  norm_num at h
  linarith only [h, logTenLower]

private theorem sqrt_ge_million {x : ℝ} (hx : (10 : ℝ)^12 ≤ x) : 1000000 ≤ √x := by
  have hx0 : 0 ≤ x := (by norm_num : (0 : ℝ) ≤ 10^12).trans hx
  rw [Real.le_sqrt (by norm_num) hx0]
  exact (by norm_num : (1000000 : ℝ)^2 ≤ 10^12).trans hx

private theorem primePowers_ge (hRH : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ)^12 ≤ t) :
    0.99346 * √t ≤ Chebyshev.psi t - Chebyshev.theta t := by
  have hRoot := (abs_le.mp (GoldbachMertensRootPointwise.psiAtMillion hRH (sqrt_ge_million ht))).1
  have ht0 : 0 ≤ t := (by norm_num : (0 : ℝ) ≤ 10^12).trans ht
  have hPow := Chebyshev.psi_sub_theta_ge_psi_add_psi_add_psi ht0
  rw [← one_div, ← Real.sqrt_eq_rpow] at hPow
  linarith only [hRoot, hPow, Chebyshev.psi_nonneg (t ^ (3 : ℝ)⁻¹),
    Chebyshev.psi_nonneg (t ^ (7 : ℝ)⁻¹)]

private noncomputable def gDeriv (t : ℝ) : ℝ :=
  -(2 / Real.log t + 3 / Real.log t ^ 2 + 2 / Real.log t ^ 3) / t ^ 3

private theorem hasDerivAt_g {t : ℝ} (ht : 1 < t) : HasDerivAt g (gDeriv t) t := by
  have ht0 : 0 < t := by linarith
  have hd := Real.hasDerivAt_log ht0.ne'
  have hLn := (Real.log_pos ht).ne'
  have hden : t ^ 2 * Real.log t ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ht0.ne') (pow_ne_zero _ hLn)
  have h := (hd.add_const 1).div (((hasDerivAt_id t).pow 2).mul (hd.pow 2)) hden
  convert h using 1
  · rfl
  · unfold gDeriv
    simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    field_simp [ht0.ne', hLn]
    ring

private theorem g_upper {t : ℝ} (ht : (10 : ℝ)^12 ≤ t) :
    0 ≤ g t ∧ g t ≤ 1.0371 / (t ^ 2 * Real.log t) := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 10^12).trans_le ht
  have hlog := log_at_least_27 ht
  have hlog0 : 0 < Real.log t := by linarith
  refine ⟨by unfold GoldbachMertensSum.g; positivity, ?_⟩
  unfold GoldbachMertensSum.g
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_right
    (show Real.log t + 1 ≤ 1.0371 * Real.log t by linarith)
    (show 0 ≤ t ^ 2 * Real.log t by positivity)
  nlinarith only [h]

private theorem gDeriv_bounds {t : ℝ} (ht : (10 : ℝ)^12 ≤ t) :
    0 ≤ -gDeriv t ∧ -gDeriv t ≤ 2.12 / (t ^ 3 * Real.log t) := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 10^12).trans_le ht
  have hlog := log_at_least_27 ht
  have hlog0 : 0 < Real.log t := by linarith
  unfold gDeriv
  rw [neg_div, neg_neg]
  refine ⟨by positivity, ?_⟩
  rw [mul_comm (t ^ 3), ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hPoly : 2 * Real.log t ^ 2 + 3 * Real.log t + 2 ≤ 2.12 * Real.log t ^ 2 := by
    nlinarith only [hlog, mul_nonneg (sub_nonneg.mpr hlog) hlog0.le]
  calc
    _ = (2 * Real.log t ^ 2 + 3 * Real.log t + 2) / Real.log t ^ 3 := by field_simp
    _ ≤ (2.12 * Real.log t ^ 2) / Real.log t ^ 3 :=
      div_le_div_of_nonneg_right hPoly (by positivity)
    _ = _ := by field_simp

private noncomputable def invSqrtLog (t : ℝ) : ℝ := 1 / (√t * Real.log t)

private theorem hasDerivAt_scaled_invSqrtLog {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun u => 1.91985 * invSqrtLog u)
      (-(1.91985 * (Real.log t / 2 + 1)) / (t * √t * Real.log t ^ 2)) t := by
  have ht0 : 0 < t := by linarith
  have hL0 := Real.log_pos ht
  have hs := Real.sqrt_pos.2 ht0
  have hd := (hasDerivAt_const t (1 : ℝ)).div
    ((Real.hasDerivAt_sqrt ht0.ne').mul (Real.hasDerivAt_log ht0.ne'))
    (mul_ne_zero hs.ne' hL0.ne')
  convert hd.const_mul 1.91985 using 1
  · rfl
  · simp only [Pi.mul_apply, zero_mul, one_mul, zero_sub, mul_pow]
    rw [Real.sq_sqrt ht0.le]
    field_simp
    rw [Real.sq_sqrt ht0.le]
    ring

private theorem intervalIntegrable_of_continuousAt {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hF : ∀ t ∈ Set.Icc a b, ContinuousAt F t) :
    IntervalIntegrable F volume a b :=
  ContinuousOn.intervalIntegrable_of_Icc hab (fun t ht => (hF t ht).continuousWithinAt)

private theorem weightedPowers_lower (hRH : RiemannHypothesis) {a b : ℝ} (ha : (10 : ℝ)^12 ≤ a) (hab : a ≤ b) :
    1.91985 * invSqrtLog a - 1.91985 * invSqrtLog b ≤
      ∫ t in a..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
  let G (t : ℝ) : ℝ := 1.91985 * invSqrtLog t
  let F (t : ℝ) : ℝ := -(1.91985 * (Real.log t / 2 + 1)) / (t * √t * Real.log t ^ 2)
  have ha1 : 1 < a := (by norm_num : (1 : ℝ) < 10^12).trans_le ha
  have hF : IntervalIntegrable F volume a b := by
    apply intervalIntegrable_of_continuousAt hab
    intro t ht
    have htp := ha1.trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hd := Real.continuousAt_log ht0.ne'
    have hden := (continuousAt_id.mul Real.continuous_sqrt.continuousAt).mul (hd.pow 2)
    exact ((hd.div_const 2).add continuousAt_const).const_mul 1.91985 |>.neg |>.div hden
      (mul_ne_zero (mul_ne_zero ht0.ne' (Real.sqrt_pos.2 ht0).ne') (pow_ne_zero _ (Real.log_pos htp).ne'))
  have hd (t : ℝ) (ht : t ∈ Set.uIcc a b) : HasDerivAt G (F t) t := by
    rw [Set.uIcc_of_le hab] at ht
    exact hasDerivAt_scaled_invSqrtLog (ha1.trans_le ht.1)
  have hg : ContinuousOn g (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (hasDerivAt_g (ha1.trans_le ht.1)).continuousAt.continuousWithinAt
  have hP : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume a b :=
    (Chebyshev.psi_mono.intervalIntegrable.sub Chebyshev.theta_mono.intervalIntegrable).mul_continuousOn hg
  have hC : (∫ t in a..b, -F t) ≤ ∫ t in a..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
    apply intervalIntegral.integral_mono_on hab hF.neg hP
    intro t ht
    have htA := ha.trans ht.1
    have ht0 : 0 < t := by linarith [ha1.trans_le ht.1]
    have hL : 27.63 ≤ Real.log t := by
      have h10 : 2.3025 ≤ Real.log 10 := by
        rw [Real.log_ten_eq]
        linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]
      have h := Real.log_le_log (by positivity : 0 < (10 : ℝ)^12) htA
      rw [Real.log_pow] at h
      norm_num at h
      linarith only [h, h10]
    have hL0 : 0 < Real.log t := by linarith
    have hs : 0 < √t := Real.sqrt_pos.2 ht0
    calc
      -F t = (1.91985 * (Real.log t / 2 + 1)) / (t * √t * Real.log t ^ 2) := by simp [F, neg_div]
      _ ≤ 0.99346 * (Real.log t + 1) / (t * √t * Real.log t ^ 2) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        linarith only [hL]
      _ = (0.99346 * √t) * g t := by
        unfold GoldbachMertensSum.g
        have hSq : t ^ 2 = (t * √t) * √t := by
          rw [mul_assoc, ← pow_two, Real.sq_sqrt ht0.le, pow_two]
        rw [hSq]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (primePowers_ge hRH htA) (g_upper htA).1
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hF] at hC
  simpa only [G, neg_sub] using hC

private theorem psiErrorPrimitive_hasRightDeriv {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt psiErrorPrimitive (Chebyshev.psi t - t) (Set.Ioi t) t := by
  have hd : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
    convert ((hasDerivAt_id t).pow 2).div_const 2 using 1
    · rfl
    · change t = (2 : ℝ) * t ^ (1 : ℕ) * 1 / 2
      ring
  exact (psiIntegral_hasRightDeriv ht).sub hd.hasDerivWithinAt

private theorem primitive_mul_g_bounds (hRH : RiemannHypothesis) {t : ℝ} (ht : (10 : ℝ)^12 ≤ t) :
    |psiErrorPrimitive t * g t| ≤ 0.04792 * invSqrtLog t := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 10^12).trans_le ht
  have hs : 0 < √t := Real.sqrt_pos.2 ht0
  have hL : 0 < Real.log t := Real.log_pos ((by norm_num : (1 : ℝ) < 10^12).trans_le ht)
  obtain ⟨hg0, hg⟩ := g_upper ht
  calc
    _ ≤ (0.046204 * (t * √t)) * (1.0371 / (t ^ 2 * Real.log t)) := by
      rw [abs_mul, abs_of_nonneg hg0]
      exact mul_le_mul (psiErrorPrimitive_bound hRH ht) hg hg0 (by positivity)
    _ = (0.046204 * 1.0371) * invSqrtLog t := by
      unfold invSqrtLog
      have hsq : t ^ 2 = (t * √t) * √t := by
        rw [mul_assoc, ← pow_two, Real.sq_sqrt ht0.le, pow_two]
      rw [hsq]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold invSqrtLog; positivity)

-- Factor out t⁻³ before integrating the zero sum a second time.
private noncomputable def logWeight (t : ℝ) :=
  2 / Real.log t + 3 / Real.log t ^ 2 + 2 / Real.log t ^ 3

private noncomputable def logWeight' (t : ℝ) :=
  -(2 + 6 / Real.log t + 6 / (Real.log t)^2) / (t * (Real.log t)^2)

private theorem logWeight_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt logWeight (logWeight' t) t := by
  have ht0 : 0 < t := by linarith
  have hl := (Real.log_pos ht).ne'
  have hd := Real.hasDerivAt_log ht0.ne'
  have h := (((hasDerivAt_const t (2 : ℝ)).div hd hl).add
    ((hasDerivAt_const t (3 : ℝ)).div (hd.pow 2) (pow_ne_zero _ hl))).add
    ((hasDerivAt_const t (2 : ℝ)).div (hd.pow 3) (pow_ne_zero _ hl))
  convert h using 1
  · rfl
  · unfold logWeight'
    simp only [zero_mul, zero_sub, Pi.pow_apply]
    field_simp [hl, ht0.ne']
    ring

private theorem logWeight_bounds {t : ℝ} (ht : (10 : ℝ)^12 ≤ t) :
    0 ≤ logWeight t ∧ logWeight t ≤ 2.12 / Real.log t ∧
    |logWeight' t| ≤ 2.24 / (t * Real.log t ^ 2) := by
  have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 10^12).trans_le ht
  have hl := log_at_least_27 ht
  have hp : 0 < Real.log t := by linarith
  refine ⟨by unfold logWeight; positivity, ?_, ?_⟩
  · have h := (gDeriv_bounds ht).2
    change -(-logWeight t / t^3) ≤ _ at h
    rw [neg_div, neg_neg, mul_comm (t ^ 3), ← div_div] at h
    exact (div_le_div_iff_of_pos_right (pow_pos ht0 3)).mp h
  · unfold logWeight'
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h₁ := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (6 : ℝ)) (by norm_num : 0 < (27 : ℝ)) hl
    have h₂ := div_le_div_of_nonneg_left (by norm_num : 0 ≤ (6 : ℝ))
      (by norm_num : 0 < (27 : ℝ)^2) (pow_le_pow_left₀ (by norm_num) hl 2)
    linarith only [h₁, h₂]

private noncomputable def spectralSlope (t : ℝ) := (∑' z, zeroTerm t z).re / t^3

private theorem signedFormulaRemainder {t : ℝ} (ht : (10 : ℝ)^12 ≤ t) :
    psiErrorPrimitive t / t^3 + spectralSlope t ≤ 4 / t^2 := by
  have ht2 : 2 ≤ t := (by norm_num : (2 : ℝ) ≤ 10^12).trans ht
  have ht0 : 0 < t := by linarith
  have h := (GoldbachRealPsi.first_premise t ht2).2
  let u := (psiIntegral t : ℂ) - (((t^2/2 : ℝ) : ℂ) - ∑' z, zeroTerm t z)
  change ‖u‖ ≤ 4 * t at h
  have hv := (Complex.re_le_norm u).trans h
  simp only [u, Complex.sub_re, Complex.ofReal_re] at hv
  unfold spectralSlope psiErrorPrimitive
  rw [← add_div, div_le_div_iff₀ (pow_pos ht0 3) (pow_pos ht0 2)]
  nlinarith only [mul_le_mul_of_nonneg_right hv (sq_nonneg t)]

private theorem spectralWeightedComparison {J : ℝ → ℝ}
    (hJd : ∀ t : ℝ, 1 < t → HasDerivAt J (spectralSlope t) t)
    (hJb : ∀ t : ℝ, 0 < t → |J t| ≤ 0.0070224 / √t)
    {a b : ℝ} (ha : (10 : ℝ)^12 ≤ a) (hab : a ≤ b)
    (hint : IntervalIntegrable (fun t => gDeriv t * psiErrorPrimitive t) volume a b) :
    -(0.01608 : ℝ) * invSqrtLog a - 0.01489 * invSqrtLog b ≤
      ∫ t in a..b, gDeriv t * psiErrorPrimitive t := by
  have ha1 : 1 < a := (by norm_num : (1 : ℝ) < 10^12).trans_le ha
  have ha0 : 0 < a := by linarith
  have hLa := Real.log_pos ha1
  let H (t : ℝ) := logWeight t * J t + (0.001184 / Real.log a) / √t
  let H' (t : ℝ) := logWeight' t * J t + logWeight t * spectralSlope t -
    (0.000592 / Real.log a) / (t * √t)
  have hder {t : ℝ} (ht : 1 < t) : HasDerivAt H (H' t) t := by
    have ht0 : 0 < t := by linarith
    have hs := Real.sqrt_pos.2 ht0
    have h := ((logWeight_deriv ht).mul (hJd t ht)).add
      ((hasDerivAt_const t (0.001184 / Real.log a)).div (Real.hasDerivAt_sqrt ht0.ne') hs.ne')
    convert h using 1
    unfold H'
    simp only [zero_mul, zero_sub, Real.sq_sqrt ht0.le]
    field_simp
    ring
  have hcomp (t : ℝ) (ht : t ∈ Set.Ioo a b) : H' t ≤ gDeriv t * psiErrorPrimitive t := by
    have hta := ha.trans ht.1.le
    have ht0 := ha0.trans ht.1
    have hl := log_at_least_27 hta
    have hp := Real.log_pos (ha1.trans ht.1)
    have hs := Real.sqrt_pos.2 ht0
    have hh := Real.log_le_log ha0 ht.1.le
    obtain ⟨hD0,hD,hD'⟩ := logWeight_bounds hta
    have hJ := hJb t ht0
    have hProd : logWeight' t * J t ≤ (2.24 / (t * Real.log t^2)) * (0.0070224 / √t) := (le_abs_self (logWeight' t * J t)).trans (by
      rw [abs_mul]
      exact mul_le_mul hD' hJ (abs_nonneg _) (by positivity))
    have hExp := mul_le_mul_of_nonneg_left (signedFormulaRemainder hta) hD0
    have hSmall : 4 * logWeight t / t^2 ≤ (0.000009 / Real.log a) / (t * √t) := by
      have hL : logWeight t ≤ 2.12 / Real.log a := hD.trans (div_le_div_of_nonneg_left (by norm_num) hLa hh)
      have hScaled := (le_div_iff₀ hLa).mp hL
      have hR := sqrt_ge_million hta
      rw [div_div, div_le_div_iff₀ (pow_pos ht0 2) (by positivity)]
      have hprod := mul_le_mul_of_nonneg_right hScaled (show 0 ≤ (4 : ℝ) * t * √t by positivity)
      have hxS := mul_le_mul_of_nonneg_right hR (show 0 ≤ t * √t by positivity)
      nlinarith only [hprod, hxS, mul_nonneg (show 0 ≤ t * √t by positivity) (by norm_num : (0 : ℝ) ≤ 0.52),
        (show t * √t * √t = t^2 by rw [mul_assoc, ← pow_two, Real.sq_sqrt ht0.le, pow_two])]
    have hDecay : (2.24 / (t * Real.log t^2)) * (0.0070224 / √t) ≤
        (0.000583 / Real.log a) / (t * √t) := by
      rw [div_mul_div_comm, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hCoef : 2.24 * 0.0070224 * Real.log a ≤ 0.000583 * Real.log t^2 := by
        nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hl) hp.le, hp.le]
      nlinarith only [mul_le_mul_of_nonneg_right hCoef (show 0 ≤ t * √t by positivity)]
    change H' t ≤ (-logWeight t / t^3) * psiErrorPrimitive t
    have hAlg : (-logWeight t / t^3) * psiErrorPrimitive t =
        -(logWeight t * (psiErrorPrimitive t / t^3)) := by ring
    rw [hAlg]
    unfold H'
    have hsAlg : logWeight t * (4 / t^2) = 4 * logWeight t / t^2 := by ring
    rw [mul_add, hsAlg] at hExp
    have hSum : (0.000583 / Real.log a) / (t * √t) + (0.000009 / Real.log a) / (t * √t) =
        (0.000592 / Real.log a) / (t * √t) := by ring
    linarith only [hProd.trans hDecay, hExp, hSmall, hSum]
  have hI := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab
    (fun t (ht : t ∈ Set.Icc a b) => (hder (ha1.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t (ht : t ∈ Set.Ioo a b) => (hder (ha1.trans ht.1)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hint) hcomp
  have hJw (t : ℝ) (ht : (10 : ℝ)^12 ≤ t) : |logWeight t * J t| ≤ 0.014887488 * invSqrtLog t := by
    have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 10^12).trans_le ht
    have hp : 0 < Real.log t := by linarith [log_at_least_27 ht]
    obtain ⟨hD0,hD,_⟩ := logWeight_bounds ht
    rw [abs_mul, abs_of_nonneg hD0]
    calc
      _ ≤ (2.12 / Real.log t) * (0.0070224 / √t) :=
        mul_le_mul hD (hJb t ht0) (abs_nonneg _) (div_nonneg (by norm_num) hp.le)
      _ = _ := by unfold invSqrtLog; ring
  have hA := (abs_le.mp (hJw a ha)).2
  have hB := (abs_le.mp (hJw b (ha.trans hab))).1
  have hPa : (0.001184 / Real.log a) / √a = 0.001184 * invSqrtLog a := by unfold invSqrtLog; ring
  have hb0 := ha0.trans_le hab
  have hLb := Real.log_pos (ha1.trans_le hab)
  have hPb : 0 ≤ (0.001184 / Real.log a) / √b := by positivity
  have hKa : 0 ≤ invSqrtLog a := by unfold invSqrtLog; positivity
  have hKb : 0 ≤ invSqrtLog b := by unfold invSqrtLog; positivity
  dsimp only [H] at hI
  linarith only [hI, hA, hB, hPa, hPb, hKa, hKb]

private theorem weightedPsi_lower (hRH : RiemannHypothesis) {a b : ℝ}
    (ha : (10 : ℝ)^12 ≤ a) (hab : a ≤ b) :
    -(0.064 : ℝ) * invSqrtLog a - 0.06281 * invSqrtLog b ≤
      ∫ t in a..b, (t - Chebyshev.psi t) * g t := by
  have ha1 : 1 < a := (by norm_num : (1 : ℝ) < 10^12).trans_le ha
  have ha0 : 0 < a := by linarith
  have hLa : 0 < Real.log a := Real.log_pos ha1
  have hb := ha.trans hab
  have hF : ContinuousOn psiErrorPrimitive (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    unfold psiErrorPrimitive
    exact ((psiIntegral_continuousAt (ha0.trans_le ht.1)).sub
      (((continuousAt_id (x := t)).pow 2).div_const 2)).continuousWithinAt
  have hg : ContinuousOn g (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (hasDerivAt_g (ha1.trans_le ht.1)).continuousAt.continuousWithinAt
  have hgD (t : ℝ) (ht : t ∈ Set.Ioo (min a b) (max a b)) :
      HasDerivWithinAt g (gDeriv t) (Set.Ioi t) t := by
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact (hasDerivAt_g (ha1.trans ht.1)).hasDerivWithinAt
  have hPsiD (t : ℝ) (ht : t ∈ Set.Ioo (min a b) (max a b)) :
      HasDerivWithinAt psiErrorPrimitive (Chebyshev.psi t - t) (Set.Ioi t) t := by
    rw [min_eq_left hab, max_eq_right hab] at ht
    exact psiErrorPrimitive_hasRightDeriv (ha0.trans ht.1).le
  have hgI : IntervalIntegrable gDeriv volume a b := by
    apply intervalIntegrable_of_continuousAt hab
    intro t ht
    have ht1 := ha1.trans_le ht.1
    have ht0 : 0 < t := by linarith
    have hLog := (Real.continuousAt_log ht0.ne')
    have hn := (Real.log_pos ht1).ne'
    have c2 : ContinuousAt (fun _ : ℝ => (2 : ℝ)) t := continuousAt_const
    have c3 : ContinuousAt (fun _ : ℝ => (3 : ℝ)) t := continuousAt_const
    exact ((c2.div hLog hn).add (c3.div (hLog.pow 2) (pow_ne_zero _ hn)) |>.add
      (c2.div (hLog.pow 3) (pow_ne_zero _ hn)) |>.neg).div
      (continuousAt_id.pow 3) (pow_ne_zero _ ht0.ne')
  have hPsiI : IntervalIntegrable (fun t => Chebyshev.psi t - t) volume a b :=
    Chebyshev.psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)
  have hByParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right
    hg hF hgD hPsiD hgI hPsiI
  have hRewrite : (∫ t in a..b, (t - Chebyshev.psi t) * g t) =
      -(∫ t in a..b, g t * (Chebyshev.psi t - t)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    ring
  have hI := spectralWeightedComparison (J := fun t => (spectralPrimitive t).re)
    (fun _ ht => spectralPrimitive_re_hasDerivAt hRH ht)
    (fun t ht => (Complex.abs_re_le_norm _).trans (spectralPrimitive_bound hRH ht))
    ha hab (hgI.mul_continuousOn hF)
  have hA := (abs_le.mp (primitive_mul_g_bounds hRH ha)).1
  have hB := (abs_le.mp (primitive_mul_g_bounds hRH hb)).2
  rw [hRewrite, hByParts]
  linarith only [hI, hA, hB]

private theorem weightedTheta_lower (hRH : RiemannHypothesis) {a b : ℝ}
    (ha : (10 : ℝ)^12 ≤ a) (hab : a ≤ b) :
    (1.85585 : ℝ) * invSqrtLog a - 1.98266 * invSqrtLog b ≤
      ∫ t in a..b, (t - theta t) * g t := by
  have ha1 : 1 < a := (by norm_num : (1 : ℝ) < 10^12).trans_le ha
  have ha0 : 0 < a := by linarith
  have hL := Real.log_pos ha1
  have hKa : 0 ≤ invSqrtLog a := by unfold invSqrtLog; positivity
  have hV := weightedPsi_lower hRH ha hab
  have hP := weightedPowers_lower hRH ha hab
  have hg : ContinuousOn g (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    exact (hasDerivAt_g (ha1.trans_le ht.1)).continuousAt.continuousWithinAt
  have hVi : IntervalIntegrable (fun t => (t - Chebyshev.psi t) * g t) volume a b :=
    ((continuous_id.intervalIntegrable a b).sub Chebyshev.psi_mono.intervalIntegrable).mul_continuousOn hg
  have hPi : IntervalIntegrable (fun t => (Chebyshev.psi t - Chebyshev.theta t) * g t) volume a b :=
    (Chebyshev.psi_mono.intervalIntegrable.sub Chebyshev.theta_mono.intervalIntegrable).mul_continuousOn hg
  have hSplit : (∫ t in a..b, (t - theta t) * g t) =
      (∫ t in a..b, (t - Chebyshev.psi t) * g t) +
      ∫ t in a..b, (Chebyshev.psi t - Chebyshev.theta t) * g t := by
    rw [← intervalIntegral.integral_add hVi hPi]
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [theta_eq_chebyshev]
    ring
  rw [hSplit]
  exact (by linarith only [hKa] : (1.85585 : ℝ) * invSqrtLog a - 1.98266 * invSqrtLog b ≤
      (-(0.064 : ℝ) * invSqrtLog a - 0.06281 * invSqrtLog b) +
      (1.91985 * invSqrtLog a - 1.91985 * invSqrtLog b)).trans (add_le_add hV hP)

private theorem primePowers_upper (hRH : RiemannHypothesis) {x q : ℝ}
    (hx : (10 : ℝ)^12 ≤ x) (hq : 0 < q) (hq6 : q^6 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (1.00654 + 1.0358 / q + 0.000301392) * √x := by
  have hRoot := (abs_le.mp (GoldbachMertensRootPointwise.psiAtMillion hRH (sqrt_ge_million hx))).2
  exact primePowers_le_of_root hRH hx hq hq6 (by linarith only [hRoot])

-- The weighted integral supplies a positive contribution to the Mertens error.
private theorem errorSubEdge_ge (hRH : RiemannHypothesis)
    {a : ℝ} (ha : (10 : ℝ)^12 ≤ a) :
    1.85585 * invSqrtLog a ≤ Mertens.E₂p a - (theta a - a) * w a := by
  have ha2 : 2 ≤ a := (by norm_num : (2 : ℝ) ≤ 10^12).trans ha
  have hlim : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have hTail : Tendsto (fun b : ℝ => 2.98266 / Real.log b) atTop (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (2.98266 : ℝ)
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using h
  have hMain : Tendsto (fun b => 1.85585 * invSqrtLog a + (Mertens.E₂p b - 2.98266 / Real.log b))
      atTop (𝓝 (1.85585 * invSqrtLog a)) := by
    simpa only [sub_zero, add_zero] using (hlim.sub hTail).const_add (1.85585 * invSqrtLog a)
  apply le_of_tendsto hMain
  filter_upwards [eventually_ge_atTop a] with b hab
  have hb := ha.trans hab
  have hb0 : 0 < b := by linarith [ha2.trans hab]
  have hL := log_at_least_27 hb
  have hLb : 0 < Real.log b := by linarith
  have hEdge : (theta b - b) * w b ≤ 1 / Real.log b := by
    have hθ := Chebyshev.theta_le_log4_mul_x hb0.le
    have h4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
      linarith [Real.log_two_lt_d9]
    rw [theta_eq_chebyshev, GoldbachMertensSum.w, mul_one_div]
    calc
      _ ≤ b / (b * Real.log b) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have h := mul_le_mul_of_nonneg_right h4 hb0.le
        linarith only [hθ, h]
      _ = _ := by field_simp
  have hK : invSqrtLog b ≤ 1 / Real.log b := by
    unfold invSqrtLog
    apply div_le_div_of_nonneg_left (by norm_num) hLb
    have h := sqrt_ge_million hb
    exact le_mul_of_one_le_left hLb.le (by linarith)
  have hJ := weightedTheta_lower hRH ha hab
  have hError := error_eq_split ha2 hab
  have hRest := mul_le_mul_of_nonneg_left hK (by norm_num : 0 ≤ (1.98266 : ℝ))
  rw [div_eq_mul_inv] at hEdge hRest ⊢
  linarith only [hError, hJ, hEdge, hRest]

private theorem signedEdgeHigh (hRH : RiemannHypothesis) {x : ℝ}
    (hxhi : 125999999999999 ≤ x) : x - Chebyshev.theta x ≤ 2964e-9 * x + 1.85585 * √x := by
  have hx0 : 0 ≤ x := by linarith only [hxhi]
  have hsm := GoldbachMertensPointwiseTight.psiLowerWithSmoothing hRH (by linarith only [hxhi] : 2 ≤ x)
  have hy : 11224972 ≤ √x := (Real.le_sqrt (by norm_num) hx0).2 (by linarith only [hxhi])
  have hquad := mul_le_mul_of_nonneg_right hy (Real.sqrt_nonneg x)
  have hxLo : (10 : ℝ)^12 ≤ x := (by norm_num : (10 : ℝ)^12 ≤ 125999999999999).trans hxhi
  have hPow := primePowers_upper hRH hxLo (by norm_num : 0 < (223 : ℝ))
    ((by norm_num : (223 : ℝ)^6 ≤ 125999999999999).trans hxhi)
  nlinarith only [hsm, hy, Real.sq_sqrt hx0, hquad, hPow]

private theorem lemma17At (hRH : RiemannHypothesis) {x : ℝ}
    (hx : (10 : ℝ)^12 < x)
    (hTheta : x - Chebyshev.theta x ≤ 2964e-9 * x + 1.85585 * √x) :
    lowerMain x ≤ primeSum x := by
  have hx0 : 0 < x := (by norm_num : (0 : ℝ) < 10^12).trans hx
  have hs := Real.sqrt_pos.2 hx0
  have hL : 0 < Real.log x := by linarith [log_at_least_27 hx.le]
  have hInt := errorSubEdge_ge hRH hx.le
  have hEdge : -(2964e-9 : ℝ) / Real.log x ≤ (theta x - x) * w x + 1.85585 * invSqrtLog x := by
    rw [theta_eq_chebyshev, GoldbachMertensSum.w, invSqrtLog, mul_one_div, mul_one_div]
    have hS : (1.85585 : ℝ) / (√x * Real.log x) = (1.85585 * √x) / (x * Real.log x) := by
      have hDen : x * Real.log x = √x * (√x * Real.log x) := by
        rw [← mul_assoc, ← pow_two, Real.sq_sqrt hx0.le]
      rw [hDen]
      field_simp
    rw [hS, ← add_div]
    apply (le_div_iff₀ (mul_pos hx0 hL)).2
    rw [mul_comm x, ← mul_assoc, div_mul_cancel₀ _ hL.ne']
    linarith only [hTheta]
  change Real.log (Real.log x) + mertensConstant - 2964e-9 / Real.log x ≤ primeSum x
  rw [MertensLowerTransfer.constant_eq]
  have hSum : primeSum x = Real.log (Real.log x) + Mertens.M + Mertens.E₂p x :=
    Mertens.sum_prime_div_eq x
  rw [hSum]
  rw [neg_div] at hEdge
  linarith only [hInt, hEdge]

end RH

/-- RH reduces the full Mertens lower bound to this one finite, signed Chebyshev estimate. -/
theorem lowerOfRH (hRH : RiemannHypothesis)
    (hPsi : ∀ t : ℝ, (10 : ℝ)^12 < t → t < 126000000000000 →
      t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * √t) :
    ∀ x : ℝ, (10 : ℝ)^12 < x → StrictLowerBound x := by
  apply fromLemma17 (a := (10 : ℝ)^12) le_rfl
  intro x hx
  apply RH.lemma17At hRH hx
  by_cases h : x < 126000000000000
  · have hPow := RH.primePowers_upper hRH hx.le (by norm_num : 0 < (100 : ℝ))
      ((by norm_num : (100 : ℝ)^6 ≤ 10^12).trans hx.le)
    linarith only [hPsi x hx h, hPow, Real.sqrt_nonneg x]
  · exact RH.signedEdgeHigh hRH (by linarith only [le_of_not_gt h])

/-- The lower bound on the closed upper half-line requires RH alone. -/
theorem upperRangeOfRH (hRH : RiemannHypothesis) :
    ∀ x : ℝ, 126000000000000 ≤ x → StrictLowerBound x := by
  let a : ℝ := 125999999999999
  have ha : (10 : ℝ)^12 ≤ a := by norm_num [a]
  have hUpper := fromLemma17 (a := a) ha (fun x hx =>
    RH.lemma17At hRH (ha.trans_lt hx) (RH.signedEdgeHigh hRH hx.le))
  intro x hx
  exact hUpper x (lt_of_lt_of_le (by norm_num [a] : a < (126000000000000 : ℝ)) hx)

/-- A certified value at the left endpoint would remove the first 3,842,797 real units. -/
theorem lowerOfAnchorAndGap (hRH : RiemannHypothesis)
    (hAnchor : 1000000040136 ≤ Chebyshev.psi ((10 : ℝ)^12))
    (hGap : ∀ t : ℝ, 1000003842797 < t → t < 126000000000000 →
      t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * √t) :
    ∀ x : ℝ, (10 : ℝ)^12 < x → StrictLowerBound x := by
  apply lowerOfRH hRH
  intro t ht ht'
  by_cases h : t ≤ 1000003842797
  · have hψ := hAnchor.trans (Chebyshev.psi_mono ht.le)
    have hs : 1000000 ≤ √t := (Real.le_sqrt (by norm_num) (by linarith : 0 ≤ t)).2
      ((by norm_num : (1000000 : ℝ)^2 ≤ 10^12).trans ht.le)
    linarith only [hs, hψ, h]
  · exact hGap t (lt_of_not_ge h) ht'

end GoldbachMertensTight

/-- Strict Mertens lower bounds under RH, with a finite Chebyshev input for the full range. -/
theorem Conjectures.Goldbach.RHMertensLowerBridge :
(RiemannHypothesis →
(∀ t : ℝ, (10 : ℝ)^12 < t → t < 126000000000000 →
  t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * √t) →
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))) ∧
(RiemannHypothesis → (have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (126000000000000 : ℝ) ≤ x2 → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ))) ∧
(RiemannHypothesis → 1000000040136 ≤ Chebyshev.psi ((10 : ℝ)^12) →
(∀ t : ℝ, 1000003842797 < t → t < 126000000000000 →
  t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * √t) →
(have x1 : ℝ := Real.eulerMascheroniConstant + ∑' (x1 : Nat.Primes), (Real.log ((1 : ℝ) - (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)) + (1 : ℝ) / (↑(↑x1 : ℕ) : ℝ)); ∀ (x2 : ℝ), (10 : ℝ) ^ (12 : ℕ) < x2 → x2 ≤ (10 : ℝ) ^ (15 : ℕ) → Real.log (Real.log x2) + x1 - 2964e-9 / Real.log x2 ≤ ∑ x5 ∈ Finset.range ⌈x2⌉₊ with Nat.Prime x5, (1 : ℝ) / (↑x5 : ℝ)))
 := by
  refine ⟨?_, GoldbachMertensTight.upperRangeOfRH, ?_⟩
  · intro hRH hGap
    dsimp only
    intro x hx _
    exact GoldbachMertensTight.lowerOfRH hRH hGap x hx
  · intro hRH hAnchor hGap
    dsimp only
    intro x hx _
    exact GoldbachMertensTight.lowerOfAnchorAndGap hRH hAnchor hGap x hx
/-! A right-shifted smoothing cutoff for the afbf366e Mertens window.
The explicit formula estimate is adapted from Andrew V. Sutherland’s proof
of `SchoenfeldRH.sub_psi_le_of_RH` (Apache License 2.0).
The fixed-parameter estimate is adapted from RHMertensLowerBridge. -/

open Finset Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit

open Finset ArithmeticFunction
namespace MertensMobiusWheel

theorem indicator {P n : ℕ} (hP : 0 < P) :
    (if P.Coprime n then (1:ℝ) else 0) =
    ∑ k ∈ P.divisors, if k ∣ n then (moebius k : ℝ) else 0 := by
  have he : P.divisors.filter (· ∣ n) = (P.gcd n).divisors := by
    ext k
    simp [Nat.mem_divisors, hP.ne', (Nat.gcd_pos_of_pos_left n hP).ne', Nat.dvd_gcd_iff]
  have ht : (if P.gcd n = 1 then (1:ℤ) else 0) = ∑ k ∈ (P.gcd n).divisors, moebius k := by
    rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  rw [← sum_filter, he]
  split_ifs with h
  · rw [ite_eq_left h] at ht
    exact_mod_cast ht
  · rw [ite_eq_right h] at ht
    exact_mod_cast ht

theorem prefixCount {P : ℕ} (hP : 0 < P) (a : ℕ) :
    (∑ n ∈ Ioc 0 a, if P.Coprime n then (1:ℝ) else 0) =
    ∑ k ∈ P.divisors, (moebius k : ℝ) * ((a/k : ℕ) : ℝ) := by
  simp_rw [indicator hP]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [← sum_filter]
  simp [Nat.Ioc_filter_dvd_card_eq_div, mul_comm]

theorem interval {P a b : ℕ} (hP : 0 < P) (hab : a ≤ b) :
    (((Ioc a b).filter (P.Coprime ·)).card : ℝ) =
    ∑ k ∈ P.divisors, (moebius k : ℝ) * (((b/k : ℕ) : ℝ) - ((a/k : ℕ) : ℝ)) := by
  have h := prefixCount hP b
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) hab, sum_union (Ioc_disjoint_Ioc_of_le le_rfl),
    prefixCount hP a, sum_boole] at h
  simp_rw [mul_sub]
  rw [sum_sub_distrib]
  linarith only [h]

theorem density {P : ℕ} (hP : 0 < P) :
    (P.totient : ℝ) = ∑ k ∈ P.divisors, (moebius k : ℝ) * ((P : ℝ) / k) := by
  have h := interval (P := P) hP (Nat.zero_le P)
  have he : Ioc 0 P = Ico 1 (1+P) := by ext k; simp only [mem_Ioc,mem_Ico]; omega
  rw [he, Nat.filter_coprime_Ico_eq_totient] at h
  rw [h]
  apply sum_congr rfl
  intro k hk
  rw [Nat.zero_div, Nat.cast_zero, sub_zero, Nat.cast_div (K := ℝ) (Nat.dvd_of_mem_divisors hk)
    (by exact_mod_cast (Nat.pos_of_mem_divisors hk).ne')]

private theorem floor_gap (n : ℕ) {k : ℕ} (hk : 0 < k) :
    ((n/k : ℕ) : ℝ) ≤ (n : ℝ)/k ∧ (n : ℝ)/k ≤ ((n/k : ℕ) : ℝ)+1 := by
  constructor
  · apply (le_div_iff₀ (by exact_mod_cast hk)).mpr
    exact_mod_cast Nat.div_mul_le_self n k
  · apply (div_le_iff₀ (by exact_mod_cast hk)).mpr
    rw [mul_comm]
    exact_mod_cast Nat.le_of_lt (Nat.lt_mul_div_succ n hk)

theorem coprime_interval_le {P a d : ℕ} (hP : 0 < P) :
    (((Ioc a (a+d)).filter (P.Coprime ·)).card : ℝ) ≤
      (d : ℝ) * P.totient / P + P.divisors.card := by
  rw [interval hP (by omega),density hP]
  have he : (d:ℝ) * (∑ k ∈ P.divisors, (moebius k:ℝ)*((P:ℝ)/k)) / P =
      ∑ k ∈ P.divisors, (moebius k:ℝ) * ((d:ℝ)/k) := by
    rw [Finset.mul_sum,Finset.sum_div]
    apply sum_congr rfl
    intro k hk
    field_simp
  have hc : (P.divisors.card : ℝ) = ∑ _ ∈ P.divisors, (1 : ℝ) := by simp
  rw [he, hc, ← sum_add_distrib]
  apply sum_le_sum
  intro k hk
  have hk0 := Nat.pos_of_mem_divisors hk
  obtain ⟨ha, ha'⟩ := floor_gap a hk0
  obtain ⟨hb, hb'⟩ := floor_gap (a+d) hk0
  rw [Nat.cast_add, add_div] at hb hb'
  rcases moebius_eq_or k with h | h | h <;> rw [h] <;> push_cast <;> linarith

private theorem smoothDivisor {n P : ℕ} (hsmall : n ≤ 2^47) (hpow : IsPrimePow n)
    (hbad : ¬ P.Coprime n) : n ∣ P^47 := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpow
  have hpd : p ∣ P := by
    by_contra h
    exact hbad ((hp.coprime_iff_not_dvd.mpr h).symm.pow_right k)
  have hk' : k ≤ 47 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (show 48 ≤ k by omega)
    have h2 := Nat.pow_le_pow_left hp.two_le k
    omega
  exact (pow_dvd_pow p hk').trans (pow_dvd_pow_of_dvd hpd 47)

theorem intervalMass_at {a d P : ℕ} (hP : 0 < P) (hy : a+d ≤ 2^47) :
    ∑ n ∈ Ioc a (a+d), (Λ n : ℝ) ≤
      32.58 * ((d : ℝ) * P.totient / P + P.divisors.card) + 47 * Real.log P := by
  let U := Ioc a (a+d)
  let good := U.filter (fun n => P.Coprime n)
  let bad := U.filter (fun n => ¬ P.Coprime n)
  have log33 {n : ℕ} (hp : 0 < n) (hl : n ≤ 2^47) : Real.log n ≤ 32.58 := by
    have h := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < n)
      (by exact_mod_cast hl : (n : ℝ) ≤ 2^47)
    rw [Real.log_pow] at h
    norm_num at h
    linarith only [h, Real.log_two_lt_d9]
  have hgood : ∑ n ∈ good, (Λ n : ℝ) ≤ 32.58*good.card := by
    calc
      _ ≤ ∑ _ ∈ good, (32.58:ℝ) := by
        apply sum_le_sum
        intro n hn
        have hU := mem_Ioc.mp (mem_filter.mp hn).1
        exact vonMangoldt_le_log.trans (log33 (by omega) (hU.2.trans hy))
      _ = _ := by simp; ring
  have hbad : ∑ n ∈ bad, (Λ n : ℝ) ≤ Real.log ((P^47 : ℕ) : ℝ) := by
    rw [← vonMangoldt_sum]
    calc
      _ = ∑ n ∈ bad.filter (fun n => n ∣ P^47), (Λ n : ℝ) := by
        symm
        rw [sum_filter]
        apply sum_congr rfl
        intro n hn
        split_ifs with hd
        · rfl
        · obtain ⟨hU,hC⟩ := mem_filter.mp hn
          exact (vonMangoldt_eq_zero_iff.mpr (fun h => hd (smoothDivisor ((mem_Ioc.mp hU).2.trans hy) h hC))).symm
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro n hn
          exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2, pow_ne_zero _ hP.ne'⟩
        · intros; exact vonMangoldt_nonneg
  have hg := coprime_interval_le (P := P) (a := a) (d := d) hP
  change (good.card : ℝ) ≤ _ at hg
  rw [Nat.cast_pow, Real.log_pow] at hbad
  have heq := sum_filter_add_sum_filter_not U (fun n => P.Coprime n) (fun n => (Λ n : ℝ))
  change (∑ n ∈ good, (Λ n : ℝ)) + ∑ n ∈ bad, (Λ n : ℝ) = _ at heq
  push_cast at hbad
  linarith only [heq,hgood,hbad,hg]

theorem intervalMass {a d : ℕ} (hy : a+d ≤ 2^47) :
    ∑ n ∈ Ioc a (a+d), (Λ n : ℝ) ≤ 4.618*d + 536000 := by
  let P : ℕ := 13082761331670030
  have h := intervalMass_at (P := P) (by decide) hy
  have htot : P.totient = 1854081073152000 := by
    change (Nat.totient) (2*(3*(5*(7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43))))))))))))) = _
    rw [Nat.totient_mul (show Nat.Coprime 2 (3*(5*(7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43)))))))))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 3 (5*(7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43))))))))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 5 (7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43)))))))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 7 (11*(13*(17*(19*(23*(29*(31*(37*(41*43))))))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 11 (13*(17*(19*(23*(29*(31*(37*(41*43)))))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 13 (17*(19*(23*(29*(31*(37*(41*43))))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 17 (19*(23*(29*(31*(37*(41*43)))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 19 (23*(29*(31*(37*(41*43))))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 23 (29*(31*(37*(41*43)))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 29 (31*(37*(41*43))) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 31 (37*(41*43)) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 37 (41*43) by decide)]
    rw [Nat.totient_mul (show Nat.Coprime 41 43 by decide)]
    norm_num [Nat.totient_prime]
  have hcard : P.divisors.card = 16384 := by
    change ((2*(3*(5*(7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43))))))))))))) : ℕ).divisors.card = _
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 2 (3*(5*(7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43)))))))))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 3 (5*(7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43))))))))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 5 (7*(11*(13*(17*(19*(23*(29*(31*(37*(41*43)))))))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 7 (11*(13*(17*(19*(23*(29*(31*(37*(41*43))))))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 11 (13*(17*(19*(23*(29*(31*(37*(41*43)))))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 13 (17*(19*(23*(29*(31*(37*(41*43))))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 17 (19*(23*(29*(31*(37*(41*43)))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 19 (23*(29*(31*(37*(41*43))))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 23 (29*(31*(37*(41*43)))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 29 (31*(37*(41*43))) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 31 (37*(41*43)) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 37 (41*43) by decide)]
    rw [Nat.Coprime.card_divisors_mul (show Nat.Coprime 41 43 by decide)]
    decide
  rw [htot,hcard] at h
  have hl := Real.log_le_log (by norm_num [P] : 0 < (P:ℝ)) (by norm_num [P] : (P:ℝ) ≤ 2^54)
  rw [Real.log_pow] at hl
  norm_num only [P,Nat.cast_ofNat] at h hl
  nlinarith only [h,hl,Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) d]


end MertensMobiusWheel


namespace MertensShiftedCutoff

private theorem smoothed_deficit (hRH : RiemannHypothesis) (x : ℕ) (hx : 2 ≤ x) (lam : ℝ) (hlam : 2 < lam)
    (hne : ∀ k : ℕ, lam ≠ 2 * k) :
    x - (∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ lam)) ≤ x / (lam + 1) + (Real.sqrt x + 1) * (lam * zeroSumW (lam + 1 / 2)) + 3 := by
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hX0 : (0 : ℝ) < x := by linarith
  have hl0 : 0 ≤ lam := by linarith
  have hne' : ∀ k : ℕ, trivZero k + (lam : ℂ) ≠ 0 := by
    intro k h
    apply hne (k + 1)
    have := congrArg re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at this
    push_cast
    linarith
  obtain ⟨hZs, hTs, hE⟩ := explicit_formula_mu x (by omega) lam (Or.inl (by linarith)) hne'
  set S : ℝ := ∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ lam) with hS
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x lam ρ
    with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x lam (trivZero k) with hTdef
   
  have h1 : pairE x lam 1 = ((lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam) : ℝ) : ℂ) := by
    have := pairE_ofReal hX0 lam 1
    rw [ofReal_one] at this
    rw [this, Real.rpow_one, one_mul]
  have hre : S = lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      - Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) - Z.re - T.re := by
    rw [h1, ← ofReal_mul, ← ofReal_sub] at hE
    have := congrArg re hE
    simpa only [sub_re, ofReal_re] using this
   
  have hT : T.re ≤ 0 := by
    rw [hTdef, Complex.re_tsum hTs]
    refine tsum_nonpos fun k => ?_
    rw [trivZero_eq_ofReal, pairE_ofReal hX0, ofReal_re]
    set r : ℝ := -(2 * ((k : ℝ) + 1)) with hr_def
    have hr : r < 0 := by rw [hr_def]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have hrl : r + lam ≠ 0 := by
      intro h
      apply hne (k + 1)
      push_cast
      rw [hr_def] at h
      linarith
    have hq : 0 ≤ ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam) := by
      rcases lt_or_gt_of_ne hrl with h | h
      · exact div_nonneg_of_nonpos
          (sub_nonpos.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
      · exact div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
    have e : lam * ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r * (r + lam))
        = (lam / r) * (((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam)) := by
      field_simp
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hl0 hr.le) hq
   
  have hZ : ‖Z‖ ≤ lam * (Real.sqrt x + 1) * zeroSumW (lam + 1 / 2) := by
    refine norm_tsum_zero_le hRH (by linarith) _ _ fun ρ => ?_
    have hρ := riemannXi_zero_re_of_RH hRH ρ.2
    have hnum : ‖((x : ℝ) : ℂ) ^ (ρ : ℂ) - ((x : ℝ) : ℂ) ^ (-(lam : ℂ))‖ ≤ Real.sqrt x + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_cpow_eq_rpow_re_of_pos hX0, hρ, Real.sqrt_eq_rpow]
      · rw [norm_cpow_eq_rpow_re_of_pos hX0, neg_re, ofReal_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
    have hden : ‖(ρ : ℂ) + lam‖ = ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp [hρ]
      ring
    unfold pairE
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl0, hden]
    calc _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (lam * (Real.sqrt x + 1) /
          (‖(ρ : ℂ)‖ * ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ)‖)) := by gcongr
      _ = _ := by ring
   
  have hxl0 : 0 ≤ (x : ℝ) ^ (-lam) := by positivity
  have hxl1 : (x : ℝ) ^ (-lam) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hlog0 := log_two_pi_nonneg
  have hlog2 := log_two_pi_le_two
  have hZre : Z.re ≤ ‖Z‖ := re_le_norm Z
  have e1 : (x : ℝ) - lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      = x / (lam + 1) + lam / (1 + lam) * (x : ℝ) ^ (-lam) := by
    field_simp
    ring
  have e2 : lam / (1 + lam) * (x : ℝ) ^ (-lam) ≤ 1 := by
    have : lam / (1 + lam) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ lam / (1 + lam) := by positivity
    nlinarith
  have e3 : Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) ≤ 2 := by nlinarith
  have e4 : (Real.sqrt x + 1) * (lam * zeroSumW (lam + 1 / 2))
      = lam * (Real.sqrt x + 1) * zeroSumW (lam + 1 / 2) := by ring
  change (x : ℝ) - S ≤ _
  linarith only [hre, hT, hZre, hZ, e1, e2, e3, e4]

private theorem log_smoothing_le : Real.log ((2356193 + 1 / 2) / Real.pi) ≤ 13.527829 := by
  have harg : (2356193 + 1 / 2) / Real.pi ≤ ((2:ℝ)^4 * 3) * 5^6 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith only [Real.pi_gt_d6]
  have h := Real.log_le_log (show 0 < (2356193 + 1 / 2) / Real.pi by positivity) harg
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by norm_num),
    Real.log_pow, Real.log_pow] at h
  norm_num at h
  linarith only [h, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

theorem smoothing_spectral_bound (hRH : RiemannHypothesis) :
    2356193 * SchoenfeldRH.zeroSumW (2356193 + 1 / 2) ≤ 29.37191 := by
  let b : ℝ := 2356193 + 1 / 2
  have h := GoldbachMertensTight.zeroSum_sharp hRH b (by norm_num [b])
  have hlog0 : 0 ≤ Real.log (b / Real.pi) := Real.log_nonneg (by
    rw [le_div_iff₀ Real.pi_pos]; dsimp [b]; linarith only [Real.pi_lt_four])
  have hs := pow_le_pow_left₀ hlog0 log_smoothing_le 2
  have hfrac : Real.log (b / Real.pi)^2 / (2 * Real.pi) ≤ (13.527829 : ℝ)^2/(2*3.141592) := by
    exact (div_le_div_of_nonneg_right hs (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [Real.pi_gt_d6]))
  have hsmall : 2356193 * SchoenfeldRH.zeroSumW b ≤ b * SchoenfeldRH.zeroSumW b :=
    mul_le_mul_of_nonneg_right (by norm_num [b]) (SchoenfeldRH.zeroSumW_nonneg _)
  change _ * SchoenfeldRH.zeroSumW b ≤ _
  linarith only [hsmall, h, hfrac]


private theorem intervalMass {a d : ℕ} (hy : a+d ≤ 2^47) :
    ∑ n ∈ Ioc a (a+d), (Λ n : ℝ) ≤ (4.618:ℝ)*d + 536000 :=
  MertensMobiusWheel.intervalMass hy

private theorem triangularMass (a d : ℕ) (hy : a+d ≤ 2^47) :
    ∑ n ∈ Ioc a (a+d), (Λ n : ℝ) * ((a+d : ℕ) - (n : ℝ)) ≤
      2.309*(d : ℝ)*((d : ℝ)-1) + 536000*d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hyp : a+d ≤ 2^47 := by omega
    have hprev := ih hyp
    rw [Nat.add_succ, sum_Ioc_succ_top (by omega : a ≤ a+d)]
    simp only [Nat.cast_succ, sub_self, mul_zero, add_zero]
    have he (n : ℕ) : (Λ n : ℝ) * ((↑(a+d) + 1 : ℝ) - n) =
        (Λ n : ℝ) * (↑(a+d) - n) + Λ n := by ring
    simp_rw [he]
    rw [sum_add_distrib]
    linarith only [hprev, intervalMass hyp]

/-- Loss from shifting the smooth cutoff from `a` to `a+d`. -/
private theorem shifted_sum_le (a d k : ℕ) (ha : 1 ≤ a) 
    (htop : a+d ≤ 2^47) :
    (∑ n ∈ Ioo 0 (a+d), (Λ n : ℝ) * (1 - ((n : ℝ)/(a+d : ℕ)) ^ (k : ℝ))) ≤
      Chebyshev.psi a + (k / (a+d : ℕ) : ℝ) * (2.309*(d : ℝ)*((d : ℝ)-1) + 536000*d) := by
  let y := a+d
  let f (n : ℕ) := (Λ n : ℝ) * (1 - ((n : ℝ) / y) ^ (k : ℝ))
  have hy : 0 < (y : ℝ) := by dsimp [y]; positivity
  have hbase : ∑ n ∈ Ioc 0 a, f n ≤ Chebyshev.psi a := by
    rw [Chebyshev.psi, Nat.floor_natCast]
    apply sum_le_sum
    intro n _
    have hp : 0 ≤ ((n : ℝ) / y) ^ (k : ℝ) := by positivity
    dsimp only [f]
    nlinarith only [mul_nonneg (vonMangoldt_nonneg (n := n)) hp]
  have htail : ∑ n ∈ Ioc a y, f n ≤ ∑ n ∈ Ioc a y, (k/y) * ((Λ n : ℝ) * ((y:ℝ) - n)) := by
    apply sum_le_sum
    intro n hn
    obtain ⟨hna,hny⟩ := mem_Ioc.mp hn
    have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hny' : (n:ℝ) ≤ y := by exact_mod_cast hny
    let u : ℝ := n / (y : ℝ)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hu1 : u ≤ 1 := (div_le_one hy).mpr hny'
    have hw := one_add_mul_sub_le_pow (by linarith : -1 ≤ u) k
    have hw0 := pow_le_one₀ hu hu1 (n := k)
    let C : ℝ := Λ n
    have hC : 0 ≤ C := vonMangoldt_nonneg
    change (Λ n : ℝ) * (1-u^(k : ℝ)) ≤ _
    rw [Real.rpow_natCast]
    calc
      _ ≤ C * (k*(1-u)) := mul_le_mul_of_nonneg_left (by linarith only [hw]) hC
      _ = _ := by dsimp [u, C]; field_simp
  rw [sum_Ioo_eq_sum_Ioc _ (by omega)]
  change (∑ n ∈ Ioc 0 y, f n) ≤ _
  rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le a) (show a ≤ y by dsimp [y]; omega),
    sum_union (Ioc_disjoint_Ioc_of_le (le_refl a))]
  rw [← mul_sum] at htail
  exact add_le_add hbase (htail.trans (mul_le_mul_of_nonneg_left (triangularMass a d htop) (by positivity)))

/-- Shifted explicit formula for any integral displacement and odd smoothing exponent
up to 2^47. The triangular correction uses a Möbius count over the divisors of the primorial through 43 and the
exact sum of the von Mangoldt weights over the divisors of a power of this primorial. -/
theorem shiftedPsiBound (hRH : RiemannHypothesis) (a d k : ℕ) (ha : 2 ≤ a) (hk : 2 < k)
    (hodd : Odd k) (htop : a+d ≤ 2^47) :
    let y : ℝ := (a+d : ℕ)
    (a:ℝ) - Chebyshev.psi a ≤ y/(k+1) + (√y+1)*(k*zeroSumW (k+1/2)) + 3 - d +
      k/y * (2.309*(d:ℝ)*((d:ℝ)-1) + 536000*d) := by
  dsimp only
  have hne (m : ℕ) : (k : ℝ) ≠ 2*m := by
    intro he
    have hnat : k = 2*m := by exact_mod_cast he
    obtain ⟨j, hj⟩ := hodd
    omega
  have he := smoothed_deficit hRH (a+d) (by omega) k (by exact_mod_cast hk) hne
  have hs := shifted_sum_le a d k (by omega) htop
  have hy : ((a+d : ℕ) : ℝ) = a+d := by push_cast; rfl
  linarith only [he, hs, hy]

/-- The short interval at the former upper edge satisfies the exact signed ψ budget under RH. -/
theorem psiOnUpperStrip (hRH : RiemannHypothesis) {x : ℝ}
    (hx : 121829999999999 ≤ x) (hx' : x ≤ 126000000000000) :
    x - Chebyshev.psi x ≤ 2964e-9 * x + 0.84433 * √x := by
  let a := ⌊x⌋₊
  let y := a + 11080000
  have hxa : (a:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hax : x < (a:ℝ) + 1 := Nat.lt_floor_add_one x
  have ha0 : 121829999999999 ≤ a := Nat.le_floor (by exact_mod_cast hx)
  have hy0 : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by dsimp [y]; omega)
  have hya : (y : ℝ) = (a : ℝ) + 11080000 := by simp [y]
  have hyhi : (y : ℝ) ≤ 2 ^ 47 := by rw [hya]; linarith only [hxa, hx']
  have htop : y ≤ 2^47 := by exact_mod_cast hyhi
  have h := smoothed_deficit hRH y (by dsimp [y]; omega) 2356193 (by norm_num) (by
    intro k h
    have h' : (2356193 : ℕ) = 2*k := by exact_mod_cast h
    omega)
  have hc := shifted_sum_le a 11080000 2356193 (by omega) htop
  change (∑ n ∈ Ioo 0 y, (Λ n : ℝ) * (1-((n:ℝ)/y)^(2356193:ℝ))) ≤ Chebyshev.psi a +
    2356193 / (y:ℝ) * (2.309 * 11080000 * (11080000-1) + 536000*11080000) at hc
  have hcost : 2356193 / (y:ℝ) * (2.309 * 11080000 * (11080000-1) + 536000*11080000) ≤ 5597124 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hy0]; rw [hya]
    have hn : 121829999999999 ≤ (a : ℝ) := by exact_mod_cast ha0
    linarith only [hn]
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hsq := Real.sq_sqrt hx0
  have hs : 11037662 ≤ √x := (Real.le_sqrt (by norm_num) hx0).2 (by linarith only [hx])
  have hsy : √(y:ℝ) ≤ √x + 1 := (Real.sqrt_le_iff).2 ⟨by positivity, by
    rw [hya]; nlinarith only [hsq, hs, hxa]⟩
  have hz := mul_le_mul_of_nonneg_left (smoothing_spectral_bound hRH)
    (show 0 ≤ √(y:ℝ) + 1 by positivity)
  have hpsi : Chebyshev.psi x = Chebyshev.psi a := Chebyshev.psi_eq_psi_coe_floor x
  rw [hpsi]
  have ht := sq_nonneg (√x-11037662)
  nlinarith only [h, hc, hcost, hya, hxa, hax, hsy, hz, ht, hsq, hx]

/-- The full Mertens lower bound under RH needs ψ only below the improved endpoint. -/
theorem lowerOfGap (hRH : RiemannHypothesis)
    (hGap : ∀ t : ℝ, (10:ℝ)^12 < t → t < 121830000000000 →
      t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * √t) :
    ∀ x : ℝ, (10:ℝ)^12 < x → GoldbachMertensTight.StrictLowerBound x := by
  apply GoldbachMertensTight.fromLemma17 (a := (10:ℝ)^12) le_rfl
  intro t ht
  apply GoldbachMertensTight.RH.lemma17At hRH ht
  by_cases hlo : t < 121830000000000
  · have hp := GoldbachMertensTight.RH.primePowers_upper hRH ht.le (by norm_num : 0 < (100 : ℝ))
      ((by norm_num : (100:ℝ)^6 ≤ 10^12).trans ht.le)
    linarith only [hGap t ht hlo, hp, Real.sqrt_nonneg t]
  by_cases hi : 126000000000000 ≤ t
  · exact GoldbachMertensTight.RH.signedEdgeHigh hRH (by linarith only [hi])
  · have hψ := psiOnUpperStrip hRH (by linarith only [le_of_not_gt hlo]) (le_of_lt (lt_of_not_ge hi))
    have hp := GoldbachMertensTight.RH.primePowers_upper hRH ht.le (by norm_num : 0 < (222 : ℝ))
      ((by norm_num : (222:ℝ)^6 ≤ 121830000000000).trans (le_of_not_gt hlo))
    linarith only [hψ, hp, Real.sqrt_nonneg t]

/-- With RH alone, the original strict sum satisfies the bound on the closed upper half-line. -/
theorem upperOfRH (hRH : RiemannHypothesis) {x : ℝ} (hx : 121830000000000 ≤ x) :
    GoldbachMertensTight.StrictLowerBound x := by
  by_cases hhi : 126000000000000 ≤ x
  · exact GoldbachMertensTight.upperRangeOfRH hRH x hhi
  let a : ℝ := 121829999999999
  have ha : (10:ℝ)^12 ≤ a := by norm_num [a]
  refine GoldbachMertensTight.fromLemma17 (a := a) ha ?_ x (lt_of_lt_of_le (by norm_num [a] : a < (121830000000000 : ℝ)) hx)
  intro t ht
  apply GoldbachMertensTight.RH.lemma17At hRH (ha.trans_lt ht)
  by_cases htop : 126000000000000 ≤ t
  · exact GoldbachMertensTight.RH.signedEdgeHigh hRH (by linarith only [htop])
  · have hψ := psiOnUpperStrip hRH ht.le (le_of_lt (lt_of_not_ge htop))
    have hp := GoldbachMertensTight.RH.primePowers_upper hRH (ha.trans ht.le)
      (by norm_num : 0 < (222 : ℝ)) ((by norm_num [a] : (222:ℝ)^6 ≤ a).trans ht.le)
    linarith only [hψ, hp, Real.sqrt_nonneg t]

end MertensShiftedCutoff



namespace MertensFiniteZeroScore

noncomputable def critical (t : ℝ) : ℂ := 1/2 + I * t

@[simp] theorem critical_re (t : ℝ) : (critical t).re = 1 / 2 := by simp [critical]
@[simp] theorem critical_im (t : ℝ) : (critical t).im = t := by simp [critical]

theorem xi_of_critical_zeta {t : ℝ} (hz : riemannZeta (critical t) = 0) :
    riemannXi (critical t) = 0 := by
  set s := critical t
  have hre : s.re = 1/2 := critical_re t
  have h0 : s ≠ 0 := by rintro h; norm_num [h] at hre
  have h1 : s ≠ 1 := by rintro h; norm_num [h] at hre
  have hΓ : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by linarith)
  change riemannZeta s = 0 at hz
  rw [riemannZeta_def_of_ne_zero h0] at hz
  have hΛ := (div_eq_zero_iff.mp hz).resolve_right hΓ
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero, zero_div]

theorem xi_of_critical_zeta_neg {t : ℝ} (hz : riemannZeta (critical t) = 0) :
    riemannXi (critical (-t)) = 0 := by
  rw [show critical (-t) = 1 - critical t by
    apply Complex.ext <;> simp; ring, riemannXi_one_sub]
  exact xi_of_critical_zeta hz

theorem xi_zero_order_pos {ρ : ℂ} (hρ : riemannXi ρ = 0) :
    0 < analyticOrderNatAt riemannXi ρ := by
  have htop := Complex.Hadamard.analyticOrderAt_ne_top_of_exists_ne_zero
    differentiable_riemannXi riemannXi_nontrivial ρ
  have hcast := Nat.cast_analyticOrderNatAt (f := riemannXi) (z₀ := ρ) htop
  apply Nat.pos_of_ne_zero
  intro h
  rw [h, Nat.cast_zero] at hcast
  exact ((differentiable_riemannXi.analyticAt ρ).analyticOrderAt_eq_zero.mp hcast.symm) hρ

theorem distinct_conjugate_pairs {α : Type*} {t : α → ℝ}
    (hp : ∀ i, 0 < t i) (hi : Function.Injective t) :
    Function.Injective (fun a : Bool × α => critical (if a.1 then t a.2 else -t a.2)) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ h
  have he := congrArg Complex.im h
  cases b <;> cases c <;> simp at he ⊢
  all_goals first | exact hi he | linarith only [he, hp i, hp j]

end MertensFiniteZeroScore

open Finset Complex ArithmeticFunction SchoenfeldRH SchoenfeldRH.Explicit

namespace MertensFiniteZeroScore

abbrev Zero := {ρ : ℂ // riemannXi ρ = 0}

noncomputable def envelope (x : ℕ) (k : ℝ) (ρ : Zero) : ℝ :=
  k * (Real.sqrt x + 1) * ((analyticOrderNatAt riemannXi ρ : ℝ) /
    (‖(ρ : ℂ)‖ * ‖(((k+1/2 : ℝ) : ℂ)+1/2)-(ρ : ℂ)‖))

noncomputable def defect (x : ℕ) (k : ℝ) (ρ : Zero) : ℝ :=
  envelope x k ρ - ((analyticOrderNatAt riemannXi ρ : ℂ) * pairE x k ρ).re

theorem finite_real_defect {ι : Type*} {f : ι → ℂ} {M : ι → ℝ} (hf : Summable f)
    (hM : Summable M) (h : ∀ i, (f i).re ≤ M i) (F : Finset ι) :
    (∑' i, f i).re + ∑ i ∈ F, (M i - (f i).re) ≤ ∑' i, M i := by
  have hR := (Complex.hasSum_re hf.hasSum).summable
  have hD := (hM.sub hR).sum_le_tsum F (fun i _ => sub_nonneg.mpr (h i))
  rw [(hM.hasSum.sub (Complex.hasSum_re hf.hasSum)).tsum_eq] at hD
  linarith only [hD]

theorem smoothed_deficit (hRH : RiemannHypothesis) (x : ℕ) (hx : 2 ≤ x) (lam : ℝ) (hlam : 2 < lam)
    (hne : ∀ k : ℕ, lam ≠ 2 * k) (F : Finset Zero) :
    x - (∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ lam)) + ∑ ρ ∈ F, defect x lam ρ ≤ x / (lam + 1) + (Real.sqrt x + 1) * (lam * zeroSumW (lam + 1 / 2)) + 3 := by
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hX0 : (0 : ℝ) < x := by linarith
  have hl0 : 0 ≤ lam := by linarith
  have hne' : ∀ k : ℕ, trivZero k + (lam : ℂ) ≠ 0 := by
    intro k h
    apply hne (k + 1)
    have := congrArg re h
    rw [add_re, trivZero_re, ofReal_re, zero_re] at this
    push_cast
    linarith
  obtain ⟨hZs, hTs, hE⟩ := explicit_formula_mu x (by omega) lam (Or.inl (by linarith)) hne'
  set S : ℝ := ∑ n ∈ Finset.Ioo 0 x, (Λ n : ℝ) * (1 - ((n : ℝ) / x) ^ lam) with hS
  set Z : ℂ := ∑' ρ : {ρ : ℂ // riemannXi ρ = 0}, (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x lam ρ
    with hZdef
  set T : ℂ := ∑' k : ℕ, pairE x lam (trivZero k) with hTdef
   
  have h1 : pairE x lam 1 = ((lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam) : ℝ) : ℂ) := by
    have := pairE_ofReal hX0 lam 1
    rw [ofReal_one] at this
    rw [this, Real.rpow_one, one_mul]
  have hre : S = lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      - Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) - Z.re - T.re := by
    rw [h1, ← ofReal_mul, ← ofReal_sub] at hE
    have := congrArg re hE
    simpa only [sub_re, ofReal_re] using this
   
  have hT : T.re ≤ 0 := by
    rw [hTdef, Complex.re_tsum hTs]
    refine tsum_nonpos fun k => ?_
    rw [trivZero_eq_ofReal, pairE_ofReal hX0, ofReal_re]
    set r : ℝ := -(2 * ((k : ℝ) + 1)) with hr_def
    have hr : r < 0 := by rw [hr_def]; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    have hrl : r + lam ≠ 0 := by
      intro h
      apply hne (k + 1)
      push_cast
      rw [hr_def] at h
      linarith
    have hq : 0 ≤ ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam) := by
      rcases lt_or_gt_of_ne hrl with h | h
      · exact div_nonneg_of_nonpos
          (sub_nonpos.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
      · exact div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_le hX (by linarith))) h.le
    have e : lam * ((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r * (r + lam))
        = (lam / r) * (((x : ℝ) ^ r - (x : ℝ) ^ (-lam)) / (r + lam)) := by
      field_simp
    rw [e]
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonneg_of_nonpos hl0 hr.le) hq
   
  have hEnv (ρ : Zero) : ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairE x lam ρ‖ ≤ envelope x lam ρ := by
    unfold envelope
    have hρ := riemannXi_zero_re_of_RH hRH ρ.2
    have hnum : ‖((x : ℝ) : ℂ) ^ (ρ : ℂ) - ((x : ℝ) : ℂ) ^ (-(lam : ℂ))‖ ≤ Real.sqrt x + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_cpow_eq_rpow_re_of_pos hX0, hρ, Real.sqrt_eq_rpow]
      · rw [norm_cpow_eq_rpow_re_of_pos hX0, neg_re, ofReal_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
    have hden : ‖(ρ : ℂ) + lam‖ = ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply]
      simp [hρ]
      ring
    unfold pairE
    rw [norm_mul, Complex.norm_natCast, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hl0, hden]
    calc _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * (lam * (Real.sqrt x + 1) /
          (‖(ρ : ℂ)‖ * ‖(((lam + 1 / 2 : ℝ) : ℂ) + 1 / 2) - (ρ : ℂ)‖)) := by gcongr
      _ = _ := by ring
   
  have hW : Summable (fun ρ : Zero => envelope x lam ρ) :=
    (summable_zeroSumW hRH _ (by linarith : 0 < lam+1/2)).mul_left _
  have hadd := finite_real_defect hZs hW (fun ρ => (re_le_norm _).trans (hEnv ρ)) F
  have he : (∑' ρ : Zero, envelope x lam ρ) = lam * (Real.sqrt x + 1) * zeroSumW (lam+1/2) := by
    unfold envelope zeroSumW
    rw [tsum_mul_left]
  rw [he] at hadd
  have hxl0 : 0 ≤ (x : ℝ) ^ (-lam) := by positivity
  have hxl1 : (x : ℝ) ^ (-lam) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith)
  have hlog0 := log_two_pi_nonneg
  have hlog2 := log_two_pi_le_two
  have hZre : Z.re ≤ ‖Z‖ := re_le_norm Z
  have e1 : (x : ℝ) - lam * ((x : ℝ) - (x : ℝ) ^ (-lam)) / (1 + lam)
      = x / (lam + 1) + lam / (1 + lam) * (x : ℝ) ^ (-lam) := by
    field_simp
    ring
  have e2 : lam / (1 + lam) * (x : ℝ) ^ (-lam) ≤ 1 := by
    have : lam / (1 + lam) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    have h0 : 0 ≤ lam / (1 + lam) := by positivity
    nlinarith
  have e3 : Real.log (2 * Real.pi) * (1 - (x : ℝ) ^ (-lam)) ≤ 2 := by nlinarith
  have e4 : (Real.sqrt x + 1) * (lam * zeroSumW (lam + 1 / 2))
      = lam * (Real.sqrt x + 1) * zeroSumW (lam + 1 / 2) := by ring
  change (x : ℝ) - S + ∑ ρ ∈ F, defect x lam ρ ≤ _
  change Z.re + ∑ ρ ∈ F, defect x lam ρ ≤ _ at hadd
  linarith only [hre, hT, hadd, e1, e2, e3, e4]


noncomputable def coefficient (k : ℝ) (z : ℂ) : ℂ := (k : ℂ) / (z*(z+k))

noncomputable def phase (x γ : ℝ) : ℂ := Complex.exp ((γ * Real.log x : ℝ) * Complex.I)

noncomputable def normalizedScore (x k : ℝ) (z : ℂ) : ℝ :=
  ‖coefficient k z‖ - (coefficient k z * phase x z.im).re

theorem cpow_half_line {x : ℝ} (hx : 0 < x) (z : ℂ) (hz : z.re = 1/2) :
    (x : ℂ) ^ z = ((Real.sqrt x : ℝ) : ℂ) * phase x z.im := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  have h : (↑(Real.log x) : ℂ) * z =
      ((Real.log x * (1/2) : ℝ) : ℂ) + ((z.im * Real.log x : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [hz]; ring
  rw [h, Complex.exp_add, ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hx,
    ← Real.sqrt_eq_rpow]
  rfl

theorem normalizedScore_nonneg (x k : ℝ) (z : ℂ) : 0 ≤ normalizedScore x k z := by
  have hu : ‖phase x z.im‖ = 1 := by simp [phase, Complex.norm_exp]
  have h := Complex.re_le_norm (coefficient k z * phase x z.im)
  rw [norm_mul, hu, mul_one] at h
  exact sub_nonneg.mpr h

theorem defect_ge_normalized (hRH : RiemannHypothesis) (x : ℕ) (hx : 1 ≤ x)
    (k : ℝ) (hk : 0 ≤ k) (ρ : Zero) :
    (analyticOrderNatAt riemannXi ρ : ℝ) * Real.sqrt x * normalizedScore x k ρ ≤ defect x k ρ := by
  have hX : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith only [hX]
  have hr := riemannXi_zero_re_of_RH hRH ρ.2
  have hd : ‖(ρ : ℂ) + k‖ = ‖(((k+1/2 : ℝ) : ℂ)+1/2) - (ρ : ℂ)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      normSq_apply, normSq_apply]
    simp [hr]
    ring
  have henv : envelope x k ρ = (analyticOrderNatAt riemannXi ρ : ℝ) *
      (Real.sqrt x + 1) * ‖coefficient k ρ‖ := by
    unfold envelope coefficient
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hk, hd]
    ring
  let B := ((x : ℝ) : ℂ) ^ (-(k : ℂ))
  have hB : ‖B‖ ≤ 1 := by
    change ‖((x : ℝ) : ℂ) ^ (-(k : ℂ))‖ ≤ 1
    rw [norm_cpow_eq_rpow_re_of_pos hx0, neg_re, ofReal_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos hX (by linarith only [hk])
  have hB' := Complex.neg_norm_le_re (coefficient k ρ * B)
  rw [norm_mul] at hB'
  have hv : ‖coefficient k ρ‖ * ‖B‖ ≤ ‖coefficient k ρ‖ := by
    simpa using mul_le_mul_of_nonneg_left hB (norm_nonneg (coefficient k ρ))
  have hpair : pairE x k ρ = ((Real.sqrt x : ℝ) : ℂ) * (coefficient k ρ * phase x (ρ:ℂ).im)
      - coefficient k ρ * B := by
    unfold pairE
    rw [cpow_half_line hx0 _ hr]
    dsimp [coefficient,B]
    ring
  have he := mul_nonneg (show 0 ≤ (analyticOrderNatAt riemannXi ρ : ℝ) by positivity)
    (show 0 ≤ ‖coefficient k ρ‖ + (coefficient k ρ * B).re by linarith only [hB', hv])
  unfold defect normalizedScore
  rw [henv, hpair]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [Complex.mul_re] at he
  nlinarith only [he]

theorem score_le_defect (hRH : RiemannHypothesis) (x : ℕ) (hx : 1 ≤ x)
    (k : ℝ) (hk : 0 ≤ k) (ρ : Zero) :
    Real.sqrt x * normalizedScore x k ρ ≤ defect x k ρ := by
  have h₁ : (1 : ℝ) ≤ analyticOrderNatAt riemannXi ρ := by
    exact_mod_cast xi_zero_order_pos ρ.2
  have h := mul_le_mul_of_nonneg_right h₁
    (mul_nonneg (Real.sqrt_nonneg (x : ℝ)) (normalizedScore_nonneg x k ρ))
  rw [one_mul, ← mul_assoc] at h
  exact h.trans (defect_ge_normalized hRH x hx k hk ρ)

end MertensFiniteZeroScore


open MertensFiniteZeroScore in
theorem Conjectures.Goldbach.RHFiniteZeroMertensDeficit :
    RiemannHypothesis → ∀ (a d k : ℕ), 2 ≤ a → 2 < k → Odd k → a+d ≤ 2^47 →
      ∀ (F : Finset MertensFiniteZeroScore.Zero),
      let y : ℝ := (a+d : ℕ)
      (a:ℝ) - Chebyshev.psi a + √y * (∑ ρ ∈ F, MertensFiniteZeroScore.normalizedScore y k ρ) ≤
        y/(k+1) + (√y+1)*(k*SchoenfeldRH.zeroSumW (k+1/2)) + 3 - d +
        k/y * (2.309*(d:ℝ)*((d:ℝ)-1) + 536000*d) := by
  intro hRH a d k ha hk hodd htop F
  dsimp only
  have hne (m : ℕ) : (k : ℝ) ≠ 2*m := by
    intro he
    have hnat : k = 2*m := by exact_mod_cast he
    obtain ⟨j, hj⟩ := hodd
    omega
  have he := smoothed_deficit hRH (a+d) (by omega) k (by exact_mod_cast hk) hne F
  have hs := MertensShiftedCutoff.shifted_sum_le a d k (by omega) htop
  have hsum := Finset.sum_le_sum (s := F) (fun ρ _ => score_le_defect hRH (a+d)
    (by omega) k (Nat.cast_nonneg _) ρ)
  rw [← Finset.mul_sum] at hsum
  have hy : ((a+d : ℕ) : ℝ) = a+d := by push_cast; rfl
  linarith only [hsum, he, hs, hy]


open Complex MertensFiniteZeroScore

namespace FiniteScoreNumerical

private theorem coeff_close {γ k : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    ‖coefficient k (critical γ) - (-Complex.I / γ)‖ ≤ (1/2)/γ^2 + 1/k := by
  let z := critical γ
  have hz : γ ≤ ‖z‖ := (le_abs_self γ).trans (by simpa [z] using (Complex.abs_im_le_norm z))
  have hzk : k ≤ ‖z + (k : ℂ)‖ := by
    have hh := Complex.re_le_norm (z+(k:ℂ))
    simp [z] at hh
    linarith only [hh]
  have hn : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hγ hz)
  have hn' : z+(k:ℂ) ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hk hzk)
  have hnγ : (γ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hγ.ne'
  have h : coefficient k z - (-I / γ) = (1/2 : ℂ)*I/(z*γ) - 1/(z+k) := by
    unfold coefficient
    field_simp [hn, hn', hnγ]
    dsimp [z, critical]
    ring_nf
    simp
    ring
  change ‖coefficient k z - _‖ ≤ _
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hγ]
    have hh : ‖(1/2:ℂ)‖ = (1/2:ℝ) := by norm_num
    rw [hh, pow_two]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_right hz hγ.le)
  · rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le hk hzk

theorem score_sine {x k γ : ℝ} (hγ : 0 < γ) (hk : 0 < k) :
    (1-Real.sin (γ*Real.log x))/γ - (1/γ^2+2/k) ≤ normalizedScore x k (critical γ) := by
  let w := coefficient k (critical γ)
  let v : ℂ := -I / γ
  let u := phase x γ
  have hu : ‖u‖ = 1 := by simp [u, phase, Complex.norm_exp]
  have hdiff : ‖w-v‖ ≤ (1/2)/γ^2+1/k := coeff_close hγ hk
  have hnorm := norm_sub_norm_le v w
  rw [norm_sub_rev v w] at hnorm
  have hre := Complex.re_le_norm ((w-v)*u)
  rw [norm_mul, hu, mul_one, sub_mul, sub_re] at hre
  have hv : ‖v‖ = 1/γ := by simp [v, Real.norm_eq_abs, abs_of_pos hγ]
  have hs : (v*u).re = Real.sin (γ*Real.log x)/γ := by
    dsimp [v, u, phase]
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re]
    simp [Complex.mul_re]
    rw [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_im]
  change _ ≤ ‖w‖ - (w * phase x (critical γ).im).re
  rw [critical_im]
  change _ ≤ ‖w‖ - (w*u).re
  rw [hs] at hre
  rw [hv] at hnorm
  rw [sub_div]
  have e : 1/γ^2+2/k = 2*((1/2)/γ^2+1/k) := by ring
  rw [e]
  linarith only [hdiff, hnorm, hre]

end FiniteScoreNumerical

namespace FiniteScoreNumerical
abbrev base : ℝ := 118098000000000

theorem log_base :
    (32.40253586 : ℝ) ≤ Real.log base ∧ Real.log base ≤ 32.40253595 := by
  have e : base = (2:ℝ)^10 * 3^10 * 5^9 := by norm_num [base]
  rw [e, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num
  constructor <;> linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9,
    Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

theorem phase_base {γ lo hi q k : ℝ} (hl : lo ≤ γ) (hu : γ ≤ hi) (hz : 0 ≤ lo) (hk : 0 ≤ k)
    (h₁ : q-0.00002 ≤ lo*32.40253586 - k*3.14159265358979323847)
    (h₂ : hi*32.40253595 - k*3.14159265358979323846 ≤ q+0.00002) :
    |γ*Real.log base - k*Real.pi - q| ≤ 0.00002 := by
  have hm₁ := mul_le_mul hl log_base.1 (by norm_num : (0:ℝ) ≤ 32.40253586) (hz.trans hl)
  have hm₂ := mul_le_mul hu log_base.2 (le_trans (by norm_num) log_base.1) (hz.trans (hl.trans hu))
  have hp₁ := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le hk
  have hp₂ := mul_le_mul_of_nonneg_left Real.pi_lt_d20.le hk
  rw [abs_le]
  constructor <;> linarith only [hm₁,hm₂,hp₁,hp₂,h₁,h₂]

theorem sin_base {p q : ℝ} (hq : |q| ≤ 1) (hp : |p-q| ≤ 0.00002) :
    |Real.sin p - (q-q^3/6)| ≤ 0.00002+|q|^5/100 := by
  exact (abs_sub_le ..).trans (add_le_add ((Real.abs_sin_sub_sin_le p q).trans hp) (Real.sin_bound hq))

theorem phase_drift {y γ : ℝ} (hy : base ≤ y) (hγ : 0 ≤ γ) :
    Real.sin (γ*Real.log y) ≤ Real.sin (γ*Real.log base) + γ*((y-base)/base) := by
  have hb : 0 < base := by norm_num [base]
  have h := Real.abs_sin_sub_sin_le (γ*Real.log y) (γ*Real.log base)
  rw [← mul_sub, abs_mul, abs_of_nonneg hγ,
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hb hy))] at h
  have hd := Real.log_le_sub_one_of_pos (div_pos (hb.trans_le hy) hb)
  rw [Real.log_div (hb.trans_le hy).ne' hb.ne'] at hd
  have he : y/base-1 = (y-base)/base := by field_simp
  rw [he] at hd
  have hh := (le_abs_self _).trans h
  linarith only [hh, mul_le_mul_of_nonneg_left hd hγ]

theorem sine1 {γ : ℝ} (hl : 14.13472514 ≤ γ) (hu : γ ≤ 14.13472515) :
    Real.sin (γ*Real.log base) ≤ -0.61971 := by
  let p := γ*Real.log base - 146*Real.pi
  have he : γ*Real.log base = p + (73:ℤ)*(2*Real.pi) := by dsimp [p]; push_cast; ring
  have hp := phase_base (q := -0.67159) (k := 146) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := sin_base (by norm_num : |(-0.67159:ℝ)| ≤ 1) hp
  change |Real.sin p - _| ≤ _ at h
  rw [abs_le] at h
  norm_num at h
  rw [he, Real.sin_add_int_mul_two_pi]
  linarith only [h.1, h.2]

theorem sine2 {γ : ℝ} (hl : 21.02203963 ≤ γ) (hu : γ ≤ 21.02203964) :
    Real.sin (γ*Real.log base) ≤ 0.52979 := by
  let p := γ*Real.log base - 217*Real.pi
  have he : γ*Real.log base = (p+Real.pi) + (108:ℤ)*(2*Real.pi) := by dsimp [p]; push_cast; ring
  have hp := phase_base (q := -0.55821) (k := 217) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := sin_base (by norm_num : |(-0.55821:ℝ)| ≤ 1) hp
  change |Real.sin p - _| ≤ _ at h
  rw [abs_le] at h
  norm_num at h
  rw [he, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
  linarith only [h.1, h.2]

theorem sine3 {γ : ℝ} (hl : 25.01085758 ≤ γ) (hu : γ ≤ 25.01085759) :
    Real.sin (γ*Real.log base) ≤ -0.11541 := by
  let p := γ*Real.log base - 258*Real.pi
  have he : γ*Real.log base = p + (129:ℤ)*(2*Real.pi) := by dsimp [p]; push_cast; ring
  have hp := phase_base (q := -0.11569) (k := 258) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := sin_base (by norm_num : |(-0.11569:ℝ)| ≤ 1) hp
  change |Real.sin p - _| ≤ _ at h
  rw [abs_le] at h
  norm_num at h
  rw [he, Real.sin_add_int_mul_two_pi]
  linarith only [h.1, h.2]

theorem sine4 {γ : ℝ} (hl : 30.42487612 ≤ γ) (hu : γ ≤ 30.42487613) :
    Real.sin (γ*Real.log base) ≤ -0.57689 := by
  let p := γ*Real.log base - 314*Real.pi
  have he : γ*Real.log base = p + (157:ℤ)*(2*Real.pi) := by dsimp [p]; push_cast; ring
  have hp := phase_base (q := -0.61695) (k := 314) hl hu (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := sin_base (by norm_num : |(-0.61695:ℝ)| ≤ 1) hp
  change |Real.sin p - _| ≤ _ at h
  rw [abs_le] at h
  norm_num at h
  rw [he, Real.sin_add_int_mul_two_pi]
  linarith only [h.1, h.2]

end FiniteScoreNumerical
open Complex MertensFiniteZeroScore
namespace FiniteScoreNumerical

private theorem normalized_neg (y k γ : ℝ) :
    normalizedScore y k (critical (-γ)) = normalizedScore y k (critical γ) := by
  have cz : critical (-γ) = (starRingEnd ℂ) (critical γ) := by apply Complex.ext <;> simp
  have cw : coefficient k (critical (-γ)) = (starRingEnd ℂ) (coefficient k (critical γ)) := by
    rw [cz]
    simp [coefficient]
  have cu : phase y (-γ) = (starRingEnd ℂ) (phase y γ) := by
    unfold phase
    rw [← Complex.exp_conj]
    simp
  unfold normalizedScore
  simp only [critical_im, cw, cu, ← map_mul, Complex.conj_re, Complex.norm_conj]

private theorem one_lower {y γ lo hi u s : ℝ} (hy : base ≤ y) (hl : lo ≤ γ) (hu : γ ≤ hi)
    (hlo : 0 < lo) (hu1 : u ≤ 1) (hs : Real.sin (γ*Real.log base) ≤ u)
    (hb : s ≤ (1-u)/hi-(1/lo^2+2/2356193)) :
    s - (y-base)/base ≤ normalizedScore y 2356193 (critical γ) := by
  have hg := hlo.trans_le hl
  have hscore := score_sine (x := y) hg (by norm_num : (0:ℝ) < 2356193)
  have hsin := phase_drift hy hg.le
  have h1 : (1-u)/hi ≤ (1-u)/γ := div_le_div_of_nonneg_left (by linarith) hg hu
  have h2 : 1/γ^2 ≤ 1/lo^2 := by gcongr
  have h3 : (1-u)/γ - (y-base)/base ≤ (1-Real.sin (γ*Real.log y))/γ := by
    apply (le_div_iff₀ hg).2
    rw [sub_mul, div_mul_cancel₀ _ hg.ne']
    linarith only [hsin, hs]
  linarith only [hscore, h1, h2, h3, hb]

def lows : Fin 4 → ℝ := ![14.13472514, 21.02203963, 25.01085758, 30.42487612]
def highs : Fin 4 → ℝ := ![14.13472515, 21.02203964, 25.01085759, 30.42487613]
def amounts : Fin 4 → ℝ := ![0.109584,0.020103,0.042997,0.050747]
def FourRoots : Prop := ∃ t : Fin 4 → ℝ, (∀ i, lows i ≤ t i ∧ t i ≤ highs i) ∧
    ∀ i, riemannZeta (critical (t i)) = 0

set_option maxHeartbeats 800000 in
private theorem four_lower {y : ℝ} (hy : base ≤ y) {i : Fin 4} {γ : ℝ}
    (hl : lows i ≤ γ) (hu : γ ≤ highs i) :
    amounts i - (y-base)/base ≤ normalizedScore y 2356193 (critical γ) := by
  fin_cases i
  · change 14.13472514 ≤ γ at hl
    change γ ≤ 14.13472515 at hu
    apply one_lower (s := 0.109584) hy hl hu (by norm_num) _ (sine1 hl hu)
    all_goals norm_num
  · change 21.02203963 ≤ γ at hl
    change γ ≤ 21.02203964 at hu
    apply one_lower (s := 0.020103) hy hl hu (by norm_num) _ (sine2 hl hu)
    all_goals norm_num
  · change 25.01085758 ≤ γ at hl
    change γ ≤ 25.01085759 at hu
    apply one_lower (s := 0.042997) hy hl hu (by norm_num) _ (sine3 hl hu)
    all_goals norm_num
  · change 30.42487612 ≤ γ at hl
    change γ ≤ 30.42487613 at hu
    apply one_lower (s := 0.050747) hy hl hu (by norm_num) _ (sine4 hl hu)
    all_goals norm_num

theorem finite_family (h : FourRoots) {y : ℝ} (hy : base ≤ y) :
    ∃ F : Finset MertensFiniteZeroScore.Zero,
      0.446862 - 8*((y-base)/base) ≤ ∑ ρ ∈ F, normalizedScore y 2356193 ρ := by
  classical
  obtain ⟨t, ht, hz⟩ := h
  let vals (a : Bool × Fin 4) := critical (if a.1 then t a.2 else -t a.2)
  have hp (i : Fin 4) : 0 < t i := by
    apply lt_of_lt_of_le _ (ht i).1
    fin_cases i <;> norm_num [lows]
  have sep : ∀ i j : Fin 4, i ≠ j → highs i < lows j ∨ highs j < lows i := by
    intro i j h
    fin_cases i <;> fin_cases j <;> norm_num [lows,highs] at *
  have hinj : Function.Injective t := by
    intro i j he
    by_contra hij
    rcases sep i j hij with h | h
    · linarith only [(ht i).2, (ht j).1, he, h]
    · linarith only [(ht j).2, (ht i).1, he, h]
  have hz' (a : Bool × Fin 4) : riemannXi (vals a) = 0 := by
    rcases a with ⟨b,i⟩
    cases b
    · exact xi_of_critical_zeta_neg (hz i)
    · exact xi_of_critical_zeta (hz i)
  let f : (Bool × Fin 4) ↪ MertensFiniteZeroScore.Zero :=
    ⟨fun a => ⟨vals a, hz' a⟩, fun _ _ h => distinct_conjugate_pairs hp hinj (congrArg Subtype.val h)⟩
  refine ⟨Finset.univ.map f, ?_⟩
  rw [Finset.sum_map]
  have hterm (a : Bool × Fin 4) : amounts a.2 - (y-base)/base ≤
      normalizedScore y 2356193 (f a) := by
    rcases a with ⟨b,i⟩
    cases b
    · change _ ≤ normalizedScore y 2356193 (critical (-t i))
      rw [normalized_neg]
      exact four_lower hy (ht i).1 (ht i).2
    · exact four_lower hy (ht i).1 (ht i).2
  apply le_trans _ (Finset.sum_le_sum (fun a _ => hterm a))
  rw [Fintype.sum_prod_type]
  simp [Fin.sum_univ_four, amounts]
  ring_nf
  rfl

end FiniteScoreNumerical
namespace FiniteScoreNumerical

theorem psi_condition (hRH : RiemannHypothesis) (h4 : FourRoots)
    (hSpec : 2356193 * SchoenfeldRH.zeroSumW (2356193+1/2) ≤ 29.37191)
    {x : ℝ} (hx : 118097999999999 ≤ x) (hx' : x ≤ 121830000000000) :
    x - Chebyshev.psi x ≤ 2964e-9*x + 0.83865*√x := by
  let a := ⌊x⌋₊
  let y := a+10900000
  have hxa : (a:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hax : x < (a:ℝ)+1 := Nat.lt_floor_add_one x
  have ha : 118097999999999 ≤ a := Nat.le_floor (by exact_mod_cast hx)
  have hya : (y:ℝ) = a+10900000 := by simp [y]
  have hbottom : base ≤ (y:ℝ) := by dsimp [base]; rw [hya]; linarith only [hax,hx]
  have hy0 : 0 < (y:ℝ) := lt_of_lt_of_le (by norm_num [base]) hbottom
  have htop : a+10900000 ≤ 2^47 := by
    have hu : (y:ℝ) ≤ 2^47 := by rw [hya]; linarith only [hxa,hx']
    exact_mod_cast hu
  obtain ⟨F,hF⟩ := finite_family h4 hbottom
  have he := Conjectures.Goldbach.RHFiniteZeroMertensDeficit hRH a 10900000 2356193
    (by omega) (by norm_num) (by decide) htop F
  change (a:ℝ) - Chebyshev.psi a + √(y:ℝ)*(∑ ρ ∈ F, MertensFiniteZeroScore.normalizedScore y 2356193 ρ) ≤
    (y:ℝ)/(2356193+1) + (√(y:ℝ)+1)*(2356193*SchoenfeldRH.zeroSumW (2356193+1/2)) + 3 - 10900000 +
    2356193/(y:ℝ) * (2.309*10900000*(10900000-1)+536000*10900000) at he
  have hc : 2356193/(y:ℝ) * (2.309*10900000*(10900000-1)+536000*10900000) ≤ 5589812 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hy0, hya]
    linarith only [hx,hax]
  have hl : 10867290 ≤ √(y:ℝ) := (Real.le_sqrt (by norm_num) hy0.le).2 (by
    dsimp [base] at hbottom; linarith only [hbottom])
  have hu : √(y:ℝ) ≤ 11037665 := (Real.sqrt_le_left (by norm_num)).2 (by
    rw [hya]; linarith only [hxa,hx'])
  have hx0 : 0 ≤ x := by linarith only [hx]
  have hsq := Real.sq_sqrt hx0
  have hs : 10867290 ≤ √x := (Real.le_sqrt (by norm_num) hx0).2 (by linarith only [hx])
  have hsy : √(y:ℝ) ≤ √x+1 := (Real.sqrt_le_iff).2 ⟨by positivity, by
    rw [hya]; nlinarith only [hsq, hs, hxa]⟩
  have hz := mul_le_mul_of_nonneg_left hSpec (show 0 ≤ √(y:ℝ)+1 by positivity)
  have hF' := mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg (y:ℝ))
  have hg := mul_le_mul_of_nonneg_right hu
    (show 0 ≤ 8*(((y:ℝ)-base)/base) by
      exact mul_nonneg (by norm_num) (div_nonneg (sub_nonneg.mpr hbottom) (by norm_num [base])))
  dsimp [base] at hF' hg
  have hψ : Chebyshev.psi x = Chebyshev.psi a := Chebyshev.psi_eq_psi_coe_floor x
  rw [hψ]
  have ht := sq_nonneg (√x - 10867290)
  nlinarith only [he,hc,hl,hu,hF',hg,hz,hsy,hya,hxa,hax,ht,hsq,hx]

end FiniteScoreNumerical

namespace FiniteScoreNumerical

theorem psi_four (hRH : RiemannHypothesis) (h4 : FourRoots) {x : ℝ}
    (hx : 118097999999999 ≤ x) (hx' : x ≤ 121830000000000) :
    x-Chebyshev.psi x ≤ 2964e-9*x+0.83865*√x :=
  psi_condition hRH h4 (MertensShiftedCutoff.smoothing_spectral_bound hRH) hx hx'

theorem upper_four (hRH : RiemannHypothesis) (h4 : FourRoots) {x : ℝ} (hx : 118098000000000 ≤ x) :
    GoldbachMertensTight.StrictLowerBound x := by
  by_cases hh : 121830000000000 ≤ x
  · exact MertensShiftedCutoff.upperOfRH hRH hh
  let a : ℝ := 118097999999999
  have ha : (10:ℝ)^12 ≤ a := by norm_num [a]
  refine GoldbachMertensTight.fromLemma17 (a := a) ha ?_ x
    (lt_of_lt_of_le (by norm_num [a] : a < (118098000000000:ℝ)) hx)
  intro t ht
  apply GoldbachMertensTight.RH.lemma17At hRH (ha.trans_lt ht)
  by_cases he : 126000000000000 ≤ t
  · exact GoldbachMertensTight.RH.signedEdgeHigh hRH (by linarith only [he])
  · by_cases h : 121830000000000 ≤ t
    · have hψ := MertensShiftedCutoff.psiOnUpperStrip hRH (by linarith only [h]) (by linarith only [he])
      have hp := GoldbachMertensTight.RH.primePowers_upper hRH (ha.trans ht.le)
        (by norm_num : 0 < (222:ℝ)) ((by norm_num : (222:ℝ)^6 ≤ 121830000000000).trans h)
      linarith only [hψ, hp, Real.sqrt_nonneg t]
    · have hψ := psi_four hRH h4 ht.le (by linarith only [h])
      have hp := GoldbachMertensTight.RH.primePowers_upper hRH (ha.trans ht.le)
        (by norm_num : 0 < (100:ℝ)) ((by norm_num : (100:ℝ)^6 ≤ 10^12).trans (ha.trans ht.le))
      linarith only [hψ, hp, Real.sqrt_nonneg t]

end FiniteScoreNumerical

theorem Conjectures.Goldbach.RHFourWheelMertensLowerFrom (hRH : RiemannHypothesis)
    (h4 : FiniteScoreNumerical.FourRoots) {L : ℝ} (hL : (10 : ℝ)^12 ≤ L)
    (hGap : ∀ t : ℝ, L < t → t < 118098000000000 →
      t-Chebyshev.psi t ≤ 2964e-9*t+0.83865*√t) :
    ∀ x : ℝ, L < x → GoldbachMertensTight.StrictLowerBound x := by
  apply GoldbachMertensTight.fromLemma17 hL
  intro t ht
  apply GoldbachMertensTight.RH.lemma17At hRH (hL.trans_lt ht)
  by_cases he : 126000000000000 ≤ t
  · exact GoldbachMertensTight.RH.signedEdgeHigh hRH (by linarith only [he])
  · by_cases hh : 121830000000000 ≤ t
    · have hψ := MertensShiftedCutoff.psiOnUpperStrip hRH
        (by linarith only [hh]) (le_of_not_ge he)
      have hp := GoldbachMertensTight.RH.primePowers_upper hRH (hL.trans ht.le)
        (by norm_num : (0:ℝ) < 222) ((by norm_num : (222:ℝ)^6 ≤ 121830000000000).trans hh)
      linarith only [hψ, hp, Real.sqrt_nonneg t]
    · have hψ : t-Chebyshev.psi t ≤ 2964e-9*t+0.83865*√t := by
        by_cases hb : t < 118098000000000
        · exact hGap t ht hb
        · exact FiniteScoreNumerical.psi_four hRH h4 (by linarith only [hb]) (le_of_not_ge hh)
      have hp := GoldbachMertensTight.RH.primePowers_upper hRH (hL.trans ht.le)
        (by norm_num : (0:ℝ) < 100) ((by norm_num : (100:ℝ)^6 ≤ 10^12).trans (hL.trans ht.le))
      linarith only [hψ, hp, Real.sqrt_nonneg t]

theorem Conjectures.Goldbach.RHFourWheelMertensLower (hRH : RiemannHypothesis)
    (h4 : FiniteScoreNumerical.FourRoots) :
    (∀ x : ℝ, 118098000000000 ≤ x → GoldbachMertensTight.StrictLowerBound x) ∧
    ( (∀ t : ℝ, (10:ℝ)^12 < t → t < 118098000000000 → t-Chebyshev.psi t ≤ 2964e-9*t+0.83865*√t) →
      ∀ x : ℝ, (10:ℝ)^12 < x → GoldbachMertensTight.StrictLowerBound x) := by
  refine ⟨fun _ hx => FiniteScoreNumerical.upper_four hRH h4 hx, ?_⟩
  intro hGap
  apply MertensShiftedCutoff.lowerOfGap hRH
  intro t ht hu
  by_cases h : t < 118098000000000
  · exact hGap t ht h
  · exact FiniteScoreNumerical.psi_four hRH h4 (by linarith only [h]) hu.le
