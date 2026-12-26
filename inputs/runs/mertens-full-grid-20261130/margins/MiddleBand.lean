import ShiftedIngress
import MertensPhaseFourier
import BracketError
import BracketBudget
import FixedHorner
import GridCoverage
import ScalarBounds
import FourierBridge

namespace MertensFullGrid

open Real MertensAdaptive MertensKernel.Phase MertensFiniteZeroScore
open scoped BigOperators

set_option exponentiation.threshold 1024

abbrev gridSize : ℕ := 262144
abbrev fixedScale : ℕ := 2^60
abbrev gridCells : ℕ := 125242

noncomputable def gridOrigin : ℝ := Real.log 40000000000000 + 1/262144 + 1/2

/-- A checked Horner record and the checked cap of the block containing it. -/
structure CheckedCell (j : ℕ) where
  word : ℕ
  first : ℕ
  stop : ℕ
  index_eq : word / 2^(65*8) = j
  first_le : first ≤ j
  index_lt : j < stop
  stop_le : stop ≤ gridCells
  horner_ok : packedAccept gridSize word = true
  cap_ok : midpointCapGood first stop (signedField word 7)

/-- Numerical facts about midpoints and the actual roots inside their brackets. -/
structure MidpointBounds {n : ℕ} (γ root : Fin n → ℝ) : Prop where
  count : n = 65536
  mid_pos : ∀ i, 0 < γ i
  zero_pos : ∀ i, 0 < root i
  zero_inj : Function.Injective root
  zero_value : ∀ i, riemannZeta (critical (root i)) = 0
  mass_lo : 12.885005 ≤ ∑ i, 2/γ i
  mass_hi : (∑ i, 2/γ i) ≤ 12.885006
  penalty : (∑ i, 2 * proxyError 1550001 (root i)) ≤ 0.215273063
  midpoint_transfer : ∀ u : ℝ, |u| ≤ 33 →
    |(∑ i, 2 * MertensZeroReplay.BracketError.proxy u (root i)) -
      ∑ i, 2 * MertensZeroReplay.BracketError.proxy u (γ i)| ≤ 0.186070304

/-- One bound for each moment, and the imaginary numerators used by Horner. -/
structure TransformBounds {n : ℕ} (γ : Fin n → ℝ) (bins : Fin n → ℕ)
    (cells : ∀ j < gridCells, CheckedCell j) where
  residual : ∀ i, |γ i - (bins i : ℝ)*Real.pi| ≤ 1.571
  centers : ℕ → ℕ → ℂ
  errors : ℕ → ℝ
  errors_nonneg : ∀ p < 7, 0 ≤ errors p
  weighted_error : (∑ p ∈ Finset.range 7, (1/2 : ℝ)^p * errors p) ≤ 1/10
  encloses : ∀ j < gridCells, ∀ p < 7,
    ‖radixDFT gridSize (root 18)
        (bucketMoment 18 bins (shiftedMoment γ (fun i => 2/γ i) gridOrigin (1/2) bins p)) j
      - centers j p‖ ≤ errors p
  imag_eq : ∀ j (hj : j < gridCells) p, p < 7 →
    (centers j p).im = (signedField (cells j hj).word p : ℝ)/fixedScale

private theorem grid_v_bounds {j : ℕ} (hj : j < gridCells) :
    |gridOffset 18 j - 1/2| ≤ 1/2 := by
  have h : (j : ℝ) < 125242 := by exact_mod_cast hj
  rw [abs_le]
  unfold gridOffset
  norm_num
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j]

private theorem checked_horner {j : ℕ} (hj : j < gridCells) (data : CheckedCell j) :
    hornerReal (gridOffset 18 j - 1/2) 7
        (fun p => (signedField data.word p : ℝ)/fixedScale) ≤
      (signedField data.word 7 : ℝ)/fixedScale + 7/(fixedScale : ℝ) := by
  let v : ℤ := 2*(j : ℤ)-(gridSize/2 : ℕ)
  have hv : (v : ℝ)/(gridSize : ℝ) = gridOffset 18 j - 1/2 := by
    dsimp [v, gridOffset]
    push_cast
    norm_num
    ring
  have hnorm : |(v : ℝ)/(gridSize : ℝ)| ≤ 1 :=
    (hv ▸ grid_v_bounds hj).trans (by norm_num)
  have hev := horner_error (n := gridSize) (s := fixedScale) (by decide) (by decide)
    v hnorm 7 (signedField data.word)
  rw [hv] at hev
  have h := (le_abs_self _).trans hev
  have hi : hornerInt gridSize v 7 (signedField data.word) ≤ signedField data.word 7 := by
    have hp := of_decide_eq_true data.horner_ok
    unfold packedHorner at hp
    rw [data.index_eq] at hp
    exact hp
  have hir : (hornerInt gridSize v 7 (signedField data.word) : ℝ) ≤ signedField data.word 7 := by
    exact_mod_cast hi
  have hcast := div_le_div_of_nonneg_right hir (show (0 : ℝ) ≤ fixedScale by norm_num [fixedScale])
  norm_num at h ⊢
  linarith only [h, hcast]

private theorem horner_im {z : ℕ → ℂ} {v : ℝ} {a : ℕ → ℝ}
    (h : ∀ p < 7, (z p).im = a p) :
    (∑ p ∈ Finset.range 7, (v : ℂ)^p * z p).im = hornerReal v 7 a := by
  rw [hornerReal_sum, Complex.im_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, h p (Finset.mem_range.mp hp), mul_comm]

private theorem score_at {n : ℕ} {γ τ : Fin n → ℝ} {bins : Fin n → ℕ}
    (B : MidpointBounds γ τ) (cells : ∀ j < gridCells, CheckedCell j)
    (F : TransformBounds γ bins cells) {y : ℝ}
    (hy₀ : 40000000000000 ≤ y) (hy₁ : y ≤ 104000005600000) :
    ∃ R : Finset Zero, normalizedTarget y ≤ ∑ z ∈ R, normalizedScore y 1550001 z := by
  obtain ⟨j, hj, hleft, hright, hdist⟩ := midpoint_grid_cover hy₀ hy₁
  let cell := cells j hj
  let v := gridOffset 18 j - 1/2
  let u := gridOrigin + v
  have hu : u = Real.log 40000000000000 + (2*(j:ℝ)+1)/262144 := by
    dsimp [u, v, gridOrigin, gridOffset]
    norm_num
    ring
  rw [← hu] at hdist
  have hv : |v| ≤ 1/2 := grid_v_bounds hj
  have hshape (i : Fin n) : |(γ i-(bins i : ℝ)*Real.pi)*v| ≤ (1571:ℝ)/2000 := by
    rw [abs_mul]
    calc
      _ ≤ (1.571 : ℝ)*(1/2) := mul_le_mul (F.residual i) hv (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hwave := shifted_grid_sine_upper 18 j 7 γ (fun i => 2/γ i) bins
    gridOrigin (1/2) (F.centers j) F.errors (R := 1571/2000)
    (by decide) (by norm_num) hshape (F.encloses j hj)
  change (∑ i, (2/γ i)*Real.sin (γ i*u)) ≤
      (∑ p ∈ Finset.range 7, (v : ℂ)^p * F.centers j p).im +
        (∑ p ∈ Finset.range 7, |v|^p * F.errors p) +
        (∑ i, |2/γ i|) * taylorAllowance 7 (1571/2000) at hwave
  have herr : (∑ p ∈ Finset.range 7, |v|^p * F.errors p) ≤ 1/10 := by
    refine le_trans (Finset.sum_le_sum ?_) F.weighted_error
    intro p hp
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv _) (F.errors_nonneg p (Finset.mem_range.mp hp))
  have hhorner := checked_horner hj cell
  rw [horner_im (fun p hp => F.imag_eq j hj p hp)] at hwave
  have habs (i : Fin n) : |2/γ i| = 2/γ i :=
    abs_of_nonneg (div_nonneg (by norm_num) (B.mid_pos i).le)
  simp_rw [habs] at hwave
  have ht : taylorAllowance 7 ((1571:ℝ)/2000) = ((1571:ℝ)/2000)^7*(8/(7*5040)) := by
    unfold taylorAllowance
    norm_num [Nat.factorial]
  rw [ht] at hwave
  have hlog := midpoint_log_bounded hy₀ hy₁
  have hmove := (neg_le_abs _).trans (B.midpoint_transfer (Real.log y) hlog)
  have hshift : (∑ i, (2/γ i)*Real.sin (γ i*Real.log y)) -
      (∑ i, (2/γ i)*Real.sin (γ i*u)) ≤ 1/2 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _ : Fin n, (2:ℝ)/262144 := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hh := (le_abs_self _).trans ((proxy_drift (B.mid_pos i) (Real.log y) u).trans hdist)
        linarith only [hh, show (2/γ i)*Real.sin (γ i*Real.log y) =
          2*(Real.sin (γ i*Real.log y)/γ i) by ring, show (2/γ i)*Real.sin (γ i*u) =
          2*(Real.sin (γ i*u)/γ i) by ring]
      _ = _ := by simp [nsmul_eq_mul, B.count]; norm_num
  have hM : (∑ i, 2 * MertensZeroReplay.BracketError.proxy (Real.log y) (γ i)) =
      (∑ i, 2/γ i) - ∑ i, (2/γ i)*Real.sin (γ i*Real.log y) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by unfold MertensZeroReplay.BracketError.proxy; ring)
  rw [hM] at hmove
  obtain ⟨R, hR⟩ := pairScore_sum B.zero_pos B.zero_inj B.zero_value y 1550001
  refine ⟨R, ?_⟩
  have hpair : (∑ i, 2 * MertensZeroReplay.BracketError.proxy (Real.log y) (τ i)) -
      (∑ i, 2 * proxyError 1550001 (τ i)) ≤ ∑ z ∈ R, normalizedScore y 1550001 z := by
    rw [← Finset.sum_sub_distrib, ← hR, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := (le_abs_self _).trans
      (proxyScore_error (y := y) (k := 1550001) (B.zero_pos i) (by norm_num))
    change normalizedScore y 1550001 (critical (τ i)) -
      MertensZeroReplay.BracketError.proxy (Real.log y) (τ i) ≤ _ at h
    have hh := (neg_le_abs _).trans
      (proxyScore_error (y := y) (k := 1550001) (B.zero_pos i) (by norm_num))
    change -(normalizedScore y 1550001 (critical (τ i)) -
      MertensZeroReplay.BracketError.proxy (Real.log y) (τ i)) ≤ _ at hh
    linarith only [hh]
  have hcap := midpointCapGood_real cell.cap_ok
  have hstart : (0:ℝ) ≤ (cell.first : ℝ)/262144 := by positivity
  have hstop : (cell.stop : ℝ)/262144 ≤ 1/2 := by
    have h : (cell.stop : ℝ) ≤ 125242 := by exact_mod_cast cell.stop_le
    linarith only [h]
  have hleft' : (40000000000000 : ℝ)*exp (2*((cell.first : ℝ)/262144)) ≤ y := by
    refine le_trans ?_ hleft
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    have h : (cell.first : ℝ) ≤ j := by exact_mod_cast cell.first_le
    linarith only [h]
  have hright' : y ≤ (40000000000000 : ℝ)*exp (2*((cell.stop : ℝ)/262144)) := by
    refine hright.le.trans ?_
    apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
    have h : ((j+1 : ℕ) : ℝ) ≤ cell.stop := by exact_mod_cast cell.index_lt
    push_cast at h
    linarith only [h]
  have htarg := normalizedTarget_le_cap hstart hstop hleft' hright'
  have hloss := midpoint_total_loss (mass := ∑ i, 2/γ i)
     (penalty := ∑ i, 2 * proxyError 1550001 (τ i)) (move := 0.116070304)
     (transform := 0) B.mass_hi B.penalty le_rfl (by norm_num)
  change (hornerReal v 7 fun p => (signedField (cells j hj).word p : ℝ)/fixedScale) ≤ _ at hhorner
  norm_num [fixedScale] at hwave hhorner hcap hloss
  linarith only [hwave, herr, hhorner, hshift, hmove, hpair, hcap, htarg, hloss, B.mass_lo]

/-- All intervals in the middle band, with RH as the only analytic hypothesis
after the numerical structures have been populated by kernel checks. -/
theorem middleBand {n : ℕ} {γ τ : Fin n → ℝ} {bins : Fin n → ℕ}
    (hRH : RiemannHypothesis) (B : MidpointBounds γ τ)
    (cells : ∀ j < gridCells, CheckedCell j) (F : TransformBounds γ bins cells)
    {x : ℝ} (hx : 40000000000000 ≤ x) (hu : x ≤ 104000000000000) :
    x-Chebyshev.psi x ≤ 2964e-9*x + 0.83865*√x := by
  apply MertensFourier.budgetOfFloorScore hRH hx (hu.trans (by norm_num))
  have ha : 40000000000000 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hb : ⌊x⌋₊ ≤ 104000000000000 := by
    exact_mod_cast (Nat.floor_le (by linarith only [hx] : 0 ≤ x)).trans hu
  let y : ℝ := (⌊x⌋₊ + MertensFourier.shift : ℕ)
  have hy₀ : 40000000000000 ≤ y := by
    dsimp [y, MertensFourier.shift]
    exact_mod_cast (show 40000000000000 ≤ ⌊x⌋₊ + 5600000 by omega)
  have hy₁ : y ≤ 104000005600000 := by
    dsimp [y, MertensFourier.shift]
    exact_mod_cast (show ⌊x⌋₊ + 5600000 ≤ 104000005600000 by omega)
  exact score_at B cells F hy₀ hy₁

#print axioms middleBand

end MertensFullGrid
