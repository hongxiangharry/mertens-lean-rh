module
public import Conjectures.Goldbach.RHFourWheelMertensLower
@[expose] public section

open Real MertensFiniteZeroScore

namespace MertensKernel

/-- Rational data for one closed cell. The bounds are checked before this data is used. -/
structure Cell where
  lo : ℕ
  hi : ℕ
  exponent : ℕ
  shift : ℕ
  sqrtLo : ℚ
  sqrtHi : ℚ
  spectral : ℚ
  score : ℚ

def Cell.triangle (p : Cell) : ℚ :=
  (2309 / 1000 : ℚ) * p.shift * ((p.shift : ℚ) - 1) + 536000 * p.shift

def Cell.Guards (p : Cell) : Prop :=
  2 ≤ p.lo ∧ 1001 ≤ p.exponent ∧ Odd p.exponent ∧ 1 ≤ p.shift ∧
    p.hi + p.shift ≤ 2^47 ∧
    0 ≤ p.sqrtLo ∧ p.sqrtLo^2 ≤ p.lo ∧
    0 ≤ p.sqrtHi ∧ (p.hi + p.shift : ℕ) ≤ p.sqrtHi^2 ∧
    p.score ≤ p.spectral ∧
    (p.hi + p.shift : ℕ) / ((p.exponent : ℚ) + 1) +
      (p.spectral - p.score) * p.sqrtHi + p.spectral + 4 - p.shift +
      (p.exponent : ℚ) / (p.lo + p.shift : ℕ) * p.triangle ≤
    (2964 / 10^9 : ℚ) * p.lo + (83865 / 10^5 : ℚ) * p.sqrtLo

instance (p : Cell) : Decidable p.Guards := by
  unfold Cell.Guards
  infer_instance

def Cell.ScoreBound (p : Cell) : Prop :=
  ∀ y : ℝ, (p.lo + p.shift : ℕ) ≤ y → y ≤ (p.hi + p.shift : ℕ) →
    ∃ F : Finset Zero, (p.score : ℝ) ≤ ∑ z ∈ F, normalizedScore y p.exponent z

/-- A signed finite-zero certificate reduces a whole closed cell to rational guards. -/
theorem Cell.budget (p : Cell) (hRH : RiemannHypothesis) (hp : p.Guards)
    (hC : (p.exponent : ℝ) * SchoenfeldRH.zeroSumW (p.exponent + 1/2 : ℝ) ≤ p.spectral)
    (hS : p.ScoreBound) {t : ℝ} (hl : (p.lo : ℝ) ≤ t) (hu : t ≤ p.hi) :
    t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * √t := by
  obtain ⟨hlo, hk, hodd, hd, htop, hrlo, hsql, hrhi, hsqu, hgood, hguard⟩ := hp
  let a := ⌊t⌋₊
  let y : ℝ := (a + p.shift : ℕ)
  have htn : 0 ≤ t := (Nat.cast_nonneg _).trans hl
  have ha : p.lo ≤ a := Nat.le_floor hl
  have hat : (a : ℝ) ≤ t := Nat.floor_le htn
  have hta : t < (a : ℝ) + 1 := Nat.lt_floor_add_one t
  have hau : a ≤ p.hi := by exact_mod_cast hat.trans hu
  have hyl : (p.lo + p.shift : ℕ) ≤ y := by
    dsimp [y]
    exact_mod_cast Nat.add_le_add_right ha p.shift
  have hyu : y ≤ (p.hi + p.shift : ℕ) := by
    dsimp [y]
    exact_mod_cast Nat.add_le_add_right hau p.shift
  obtain ⟨F, hF⟩ := hS y hyl hyu
  have h := Conjectures.Goldbach.RHFiniteZeroMertensDeficit hRH a p.shift p.exponent
    (hlo.trans ha) (by omega) hodd ((Nat.add_le_add_right hau _).trans htop) F
  change (a : ℝ) - Chebyshev.psi a + √y * (∑ z ∈ F, normalizedScore y p.exponent z) ≤
    y / ((p.exponent : ℝ)+1) +
      (√y+1)*((p.exponent : ℝ)*SchoenfeldRH.zeroSumW (p.exponent+1/2 : ℝ)) +
      3 - p.shift + (p.exponent : ℝ)/y *
        (2.309*(p.shift : ℝ)*((p.shift : ℝ)-1) + 536000*p.shift) at h
  have htriangle : (p.triangle : ℝ) =
      2.309 * (p.shift : ℝ) * ((p.shift : ℝ) - 1) + 536000 * p.shift := by
    norm_num [Cell.triangle, Rat.cast_mul, Rat.cast_sub, Rat.cast_add, Rat.cast_div]
  rw [← htriangle] at h
  have hylpos : (0 : ℝ) < (p.lo + p.shift : ℕ) := by exact_mod_cast (show 0 < p.lo + p.shift by omega)
  have hypos := hylpos.trans_le hyl
  have htri : 0 ≤ (p.triangle : ℝ) := by
    rw [htriangle]
    have hd' : (1 : ℝ) ≤ p.shift := by exact_mod_cast hd
    positivity
  have hu₁ := div_le_div_of_nonneg_right hyu (show 0 ≤ (p.exponent : ℝ) + 1 by positivity)
  have hu₂ := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (Nat.cast_nonneg p.exponent) hylpos hyl) htri
  have hpu := mul_le_mul_of_nonneg_left hC (show 0 ≤ √y + 1 by positivity)
  have hgu := mul_le_mul_of_nonneg_left hF (sqrt_nonneg y)
  have hbound : √y ≤ (p.sqrtHi : ℝ) := by
    have hrhi' : (0 : ℝ) ≤ p.sqrtHi := by exact_mod_cast hrhi
    have hsqu' : ((p.hi + p.shift : ℕ) : ℝ) ≤ (p.sqrtHi : ℝ)^2 := by exact_mod_cast hsqu
    exact (Real.sqrt_le_left hrhi').2 (hyu.trans hsqu')
  have hbound' : (p.sqrtLo : ℝ) ≤ √t := by
    have hrlo' : (0 : ℝ) ≤ p.sqrtLo := by exact_mod_cast hrlo
    have hsql' : (p.sqrtLo : ℝ)^2 ≤ (p.lo : ℝ) := by exact_mod_cast hsql
    exact (Real.le_sqrt hrlo' htn).2 (hsql'.trans hl)
  have hgood' : (p.score : ℝ) ≤ p.spectral := by exact_mod_cast hgood
  have hfactor := mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hgood')
  have hguard' :
    ((p.hi + p.shift : ℕ) : ℝ) / ((p.exponent : ℝ) + 1) +
      ((p.spectral : ℝ) - p.score) * p.sqrtHi + p.spectral + 4 - p.shift +
      (p.exponent : ℝ) / ((p.lo + p.shift : ℕ) : ℝ) * p.triangle ≤
    2964e-9 * p.lo + 0.83865 * p.sqrtLo := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hguard
    push_cast [Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_add] at hcast
    norm_num at hcast ⊢
    exact hcast
  rw [Chebyshev.psi_eq_psi_coe_floor t]
  change t - Chebyshev.psi (a : ℝ) ≤ _
  linarith only [h, hu₁, hu₂, hpu, hgu, hfactor, hguard', hta, hbound', hl]

def logArgument {K : Type*} [Field K] (y : K) : K := 1 - y / 118098000000000
def logPolynomial {K : Type*} [Field K] (z : K) : K := -z - z^2/2 - z^3/3
def logError {K : Type*} [Field K] [LinearOrder K] (z : K) : K :=
  |z|^4 / (1 - |z|)

private theorem logEnclosure {y : ℝ} (hz : |logArgument y| < 1) :
    32.40253586 + logPolynomial (logArgument y) - logError (logArgument y) ≤ Real.log y ∧
    Real.log y ≤ 32.40253595 + logPolynomial (logArgument y) + logError (logArgument y) := by
  let z := logArgument y
  have h := Real.abs_log_sub_add_sum_range_le hz 3
  have he : 1-z = y / 118098000000000 := by unfold z logArgument; ring
  have hy' : 0 < 1-z := sub_pos.mpr (lt_of_le_of_lt (le_abs_self _) hz)
  have hy : 0 < y := by
    rw [he] at hy'
    exact (div_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 118098000000000)).mp hy'
  change |(∑ i ∈ Finset.range 3, z ^ (i+1) / ((i : ℝ)+1)) + Real.log (1-z)| ≤ logError z at h
  rw [he, Real.log_div hy.ne' (by norm_num), abs_le] at h
  norm_num [Finset.sum_range_succ] at h
  have hb := FiniteScoreNumerical.log_base
  change 32.40253586 ≤ Real.log (118098000000000 : ℝ) ∧
    Real.log (118098000000000 : ℝ) ≤ 32.40253595 at hb
  change 32.40253586 + logPolynomial z - logError z ≤ Real.log y ∧
    Real.log y ≤ 32.40253595 + logPolynomial z + logError z
  unfold logPolynomial
  constructor <;> linarith only [h.1, h.2, hb.1, hb.2]

/-- Bound the logarithm throughout a shifted cell using a fixed certified base. -/
theorem logAbs {L R y u radius : ℝ} (hzl : |logArgument L| < 1)
    (hzr : |logArgument R| < 1) (hyl : L ≤ y) (hyu : y ≤ R)
    (hlo : u - radius ≤ 32.40253586 + logPolynomial (logArgument L) - logError (logArgument L))
    (hhi : 32.40253595 + logPolynomial (logArgument R) + logError (logArgument R) ≤ u + radius) :
    |Real.log y - u| ≤ radius := by
  have hp : 0 < L := by
    have h := (le_abs_self (logArgument L)).trans_lt hzl
    unfold logArgument at h
    linarith
  have hy := hp.trans_le hyl
  have hfloor := (logEnclosure hzl).1
  have hceil := (logEnclosure hzr).2
  have hyl' := Real.log_le_log hp hyl
  have hyu' := Real.log_le_log hy hyu
  rw [abs_le]
  constructor <;> linarith only [hlo, hhi, hfloor, hceil, hyl', hyu']

/-- The cells are consecutive and cover a closed band. -/
def Chain : ℕ → List Cell → ℕ → Prop
  | start, [], stop => stop ≤ start
  | start, cell :: rest, stop =>
    cell.lo = start ∧ start ≤ cell.hi ∧ Chain cell.hi rest stop

instance (start : ℕ) (cells : List Cell) (stop : ℕ) : Decidable (Chain start cells stop) := by
  induction cells generalizing start with
  | nil => exact inferInstanceAs (Decidable (stop ≤ start))
  | cons p ps ih =>
    haveI := ih p.hi
    exact inferInstanceAs (Decidable (p.lo = start ∧ start ≤ p.hi ∧ Chain p.hi ps stop))

theorem budgetOfChain (hRH : RiemannHypothesis) {start stop : ℕ} {cells : List Cell}
    (hchain : Chain start cells stop)
    (hcover : ∀ p ∈ cells, p.Guards ∧ p.ScoreBound ∧
      (p.exponent : ℝ) * SchoenfeldRH.zeroSumW (p.exponent + 1/2 : ℝ) ≤ p.spectral)
    {t : ℝ} (hl : (start : ℝ) ≤ t) (hu : t ≤ stop) (hnt : cells ≠ []) :
    t - Chebyshev.psi t ≤ 2964e-9*t + 0.83865*√t := by
  induction cells generalizing start with
  | nil => exact (hnt rfl).elim
  | cons p ps ih =>
    obtain ⟨he, _, hc⟩ := hchain
    obtain ⟨hg, hs, hC⟩ := hcover p (by simp)
    by_cases ht : t ≤ p.hi
    · exact p.budget hRH hg hC hs (by simpa only [he] using hl) ht
    · have hp : ps ≠ [] := by
        rintro rfl
        exact ht (hu.trans (by exact_mod_cast (show stop ≤ p.hi from hc)))
      exact ih hc (fun q hq => hcover q (by simp [hq])) (le_of_not_ge ht) hp

/-- Splice a certified finite band into the existing four-zero half-line proof.
The lower endpoint is increased by one, which supplies a left limit at prime arguments. -/
theorem lowerAboveBand (hRH : RiemannHypothesis) (h4 : FiniteScoreNumerical.FourRoots) {L : ℝ}
    (hL : (10 : ℝ)^12 ≤ L)
    (hband : ∀ t : ℝ, L ≤ t → t ≤ 118098000000000 →
      t - Chebyshev.psi t ≤ 2964e-9*t + 0.83865*√t) :
    ∀ x : ℝ, L+1 ≤ x → GoldbachMertensTight.StrictLowerBound x := by
  intro x hx
  refine Conjectures.Goldbach.RHFourWheelMertensLowerFrom hRH
    h4 hL ?_ x (by linarith)
  intro t ht hu
  exact hband t ht.le hu.le

#print axioms MertensKernel.Cell.budget
#print axioms MertensKernel.logAbs
#print axioms MertensKernel.budgetOfChain
#print axioms MertensKernel.lowerAboveBand

end MertensKernel
