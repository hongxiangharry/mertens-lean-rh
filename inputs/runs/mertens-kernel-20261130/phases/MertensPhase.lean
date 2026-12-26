import Conjectures.Goldbach.RHFourWheelMertensLower

/-! Rational certificates for lower bounds on the finite-zero score. -/

namespace MertensKernel.Phase

open MertensFiniteZeroScore Complex
open scoped BigOperators

structure Row where
  turns : ℕ
  cosine : Bool
  negative : Bool
  phase : ℚ
  error : ℚ
  sineUpper : ℚ
  lower : ℚ
  deriving Repr

abbrev piLower : ℚ := 3.14159265358979323846
abbrev piUpper : ℚ := 3.14159265358979323847

/-- Number of quarter turns removed from the phase. -/
def Row.quarters (r : Row) : ℕ :=
  4 * r.turns + (if r.cosine then 1 else 0) + (if r.negative then 2 else 0)

def Row.polynomial (r : Row) : ℚ :=
  let q := r.phase
  let p := if r.cosine then 1 - q^2 / 2 else q - q^3 / 6
  if r.negative then -p else p

def Row.remainder (r : Row) : ℚ :=
  if r.cosine then |r.phase|^4 * (5/96) else |r.phase|^5 / 100

/-- Each check uses rational arithmetic and can be discharged by kernel reduction. -/
def Row.Check (r : Row) (lo hi u k : ℚ) : Prop :=
  0 < k ∧ 0 < lo ∧ 0 ≤ u ∧ |r.phase| ≤ 1 ∧
  r.phase - r.error ≤ lo * u - (r.quarters : ℚ) * piUpper / 2 ∧
  hi * u - (r.quarters : ℚ) * piLower / 2 ≤ r.phase + r.error ∧
  r.sineUpper ≤ 1 ∧
  (r.sineUpper = 1 ∨ r.polynomial + r.remainder + r.error ≤ r.sineUpper) ∧
  r.lower ≤ max 0 ((1 - r.sineUpper) / hi - (1 / lo^2 + 2 / k))

instance (r : Row) (lo hi u k : ℚ) : Decidable (r.Check lo hi u k) := by
  unfold Row.Check
  infer_instance

private lemma sin_quarters (r : Row) (q : ℝ) :
    Real.sin (q + (r.quarters : ℝ) * Real.pi / 2) =
      (if r.negative then -(if r.cosine then Real.cos q else Real.sin q)
       else (if r.cosine then Real.cos q else Real.sin q)) := by
  cases hc : r.cosine <;> cases hn : r.negative
  · have e : q + (r.quarters : ℝ) * Real.pi / 2 = q + r.turns * (2 * Real.pi) := by
      simp [Row.quarters, hc, hn]
      ring
    simp [e]
  · have e : q + (r.quarters : ℝ) * Real.pi / 2 = (q + Real.pi) + r.turns * (2 * Real.pi) := by
      simp [Row.quarters, hc, hn]
      ring
    simp [e, Real.sin_add_pi]
  · have e : q + (r.quarters : ℝ) * Real.pi / 2 = (q + Real.pi / 2) + r.turns * (2 * Real.pi) := by
      simp [Row.quarters, hc, hn]
      ring
    simp [e, Real.sin_add_pi_div_two]
  · have e : q + (r.quarters : ℝ) * Real.pi / 2 = ((q + Real.pi / 2) + Real.pi) +
        r.turns * (2 * Real.pi) := by
      simp [Row.quarters, hc, hn]
      ring
    simp [e, Real.sin_add_pi, Real.sin_add_pi_div_two]

private lemma sin_taylor (r : Row) (hq : |(r.phase : ℝ)| ≤ 1) :
    |Real.sin ((r.phase : ℝ) + (r.quarters : ℝ) * Real.pi / 2) - (r.polynomial : ℝ)| ≤
      (r.remainder : ℝ) := by
  rw [sin_quarters]
  have hn (a b : ℝ) : |-a - -b| = |a-b| := by rw [show -a - -b = b-a by ring, abs_sub_comm]
  cases hc : r.cosine <;> cases hs : r.negative
  all_goals simp only [Row.polynomial, Row.remainder, hc, hs, Bool.false_eq_true, ↓reduceIte,
    Rat.cast_sub, Rat.cast_neg, Rat.cast_div, Rat.cast_pow, Rat.cast_abs, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_one, hn]
  · exact Real.sin_bound hq
  · exact Real.sin_bound hq
  · exact Real.cos_bound hq
  · exact Real.cos_bound hq

/-- The rational row bounds the sine at the center of a log interval throughout the zero bracket. -/
theorem Row.sine_le {r : Row} {lo hi u k : ℚ} (h : r.Check lo hi u k)
    {γ : ℝ} (hlo : (lo : ℝ) ≤ γ) (hhi : γ ≤ (hi : ℝ)) :
    Real.sin (γ * (u : ℝ)) ≤ (r.sineUpper : ℝ) := by
  rcases h with ⟨_, _, hu, hq, hleft, hright, _, heasy | hpoly, _⟩
  · simpa [heasy] using Real.sin_le_one (γ * (u : ℝ))
  have hnonneg : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have hq' : |(r.phase : ℝ)| ≤ 1 := by exact_mod_cast hq
  have hpL : (piLower : ℝ) ≤ Real.pi := by
    convert Real.pi_gt_d20.le using 1
  have hpU : Real.pi ≤ (piUpper : ℝ) := by
    convert Real.pi_lt_d20.le using 1
  have hleft' : (r.phase : ℝ) - (r.error : ℝ) ≤
      (lo : ℝ) * (u : ℝ) - (r.quarters : ℝ) * (piUpper : ℝ) / 2 := by exact_mod_cast hleft
  have hright' : (hi : ℝ) * (u : ℝ) - (r.quarters : ℝ) * (piLower : ℝ) / 2 ≤
      (r.phase : ℝ) + (r.error : ℝ) := by exact_mod_cast hright
  have hpoly' : (r.polynomial : ℝ) + (r.remainder : ℝ) + (r.error : ℝ) ≤
      (r.sineUpper : ℝ) := by exact_mod_cast hpoly
  let p : ℝ := (r.phase : ℝ) + (r.quarters : ℝ) * Real.pi / 2
  have hclose : |γ * (u : ℝ) - p| ≤ (r.error : ℝ) := by
    rw [abs_le]
    have hw := Nat.cast_nonneg (α := ℝ) r.quarters
    have hl := mul_le_mul_of_nonneg_right hlo hnonneg
    have hh := mul_le_mul_of_nonneg_right hhi hnonneg
    have hpl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpL hw) (by norm_num : (0 : ℝ) ≤ 2)
    have hpu := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpU hw) (by norm_num : (0 : ℝ) ≤ 2)
    dsimp [p]
    constructor
    · calc
        -(r.error : ℝ) ≤ (lo : ℝ) * (u : ℝ) - (r.quarters : ℝ) * (piUpper : ℝ) / 2 - (r.phase : ℝ) := by
          linarith only [hleft']
        _ ≤ γ * (u : ℝ) - (r.quarters : ℝ) * Real.pi / 2 - (r.phase : ℝ) :=
          sub_le_sub_right (sub_le_sub hl hpu) _
        _ = _ := by ring
    · calc
        γ * (u : ℝ) - ((r.phase : ℝ) + (r.quarters : ℝ) * Real.pi / 2) =
            γ * (u : ℝ) - (r.quarters : ℝ) * Real.pi / 2 - (r.phase : ℝ) := by ring
        _ ≤ (hi : ℝ) * (u : ℝ) - (r.quarters : ℝ) * (piLower : ℝ) / 2 - (r.phase : ℝ) :=
          sub_le_sub_right (sub_le_sub hh hpl) _
        _ ≤ _ := by linarith only [hright']
  have hlip := (le_abs_self _).trans ((Real.abs_sin_sub_sin_le (γ * (u : ℝ)) p).trans hclose)
  have htaylor := (le_abs_self _).trans (sin_taylor r hq')
  change Real.sin p - (r.polynomial : ℝ) ≤ (r.remainder : ℝ) at htaylor
  linarith only [hlip, htaylor, hpoly']

/-- Moving away from the log midpoint loses at most the log distance per zero. -/
theorem Row.score_lower {r : Row} {lo hi u k : ℚ} (h : r.Check lo hi u k)
    {γ y : ℝ} (hlo : (lo : ℝ) ≤ γ) (hhi : γ ≤ (hi : ℝ)) :
    (r.lower : ℝ) - |Real.log y - (u : ℝ)| ≤ normalizedScore y (k : ℝ) (critical γ) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast h.1
  have hl : 0 < (lo : ℝ) := by exact_mod_cast h.2.1
  have hg := hl.trans_le hlo
  have hs := Row.sine_le h hlo hhi
  rcases h with ⟨_, _, _, _, _, _, hSine, _, hbound⟩
  have hSine' : (r.sineUpper : ℝ) ≤ 1 := by exact_mod_cast hSine
  have hbound' : (r.lower : ℝ) ≤ max 0
      ((1 - (r.sineUpper : ℝ)) / (hi : ℝ) - (1 / (lo : ℝ)^2 + 2 / (k : ℝ))) := by
    exact_mod_cast hbound
  rcases le_max_iff.mp hbound' with hzero | hbound'
  · exact (sub_nonpos.mpr (hzero.trans (abs_nonneg _))).trans (normalizedScore_nonneg ..)
  have hscore := FiniteScoreNumerical.score_sine (x := y) hg hk
  have hphase := Real.abs_sin_sub_sin_le (γ * Real.log y) (γ * (u : ℝ))
  rw [← mul_sub, abs_mul, abs_of_pos hg] at hphase
  have hphase' := (le_abs_self _).trans hphase
  have hlead : (1 - (r.sineUpper : ℝ)) / (hi : ℝ) ≤ (1 - (r.sineUpper : ℝ)) / γ :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hSine') hg hhi
  have herr : 1 / γ^2 ≤ 1 / (lo : ℝ)^2 := by gcongr
  have hmove : (1 - (r.sineUpper : ℝ)) / γ - |Real.log y - (u : ℝ)| ≤
      (1 - Real.sin (γ * Real.log y)) / γ := by
    apply (le_div_iff₀ hg).2
    rw [sub_mul, div_mul_cancel₀ _ hg.ne']
    linarith only [hphase', hs]
  linarith only [hbound', hscore, hlead, herr, hmove]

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

/-- Distinct positive ordinates provide a finite set containing both conjugates of each zero. -/
theorem pairScore_sum {n : ℕ} {t : Fin n → ℝ} (hpos : ∀ i, 0 < t i)
    (hinj : Function.Injective t) (hzeros : ∀ i, riemannZeta (critical (t i)) = 0)
    (y k : ℝ) :
    ∃ F : Finset Zero,
      2 * (∑ i, normalizedScore y k (critical (t i))) = ∑ ρ ∈ F, normalizedScore y k ρ := by
  classical
  let vals (a : Bool × Fin n) := critical (if a.1 then t a.2 else -t a.2)
  have hz (a : Bool × Fin n) : riemannXi (vals a) = 0 := by
    rcases a with ⟨b,i⟩
    cases b
    · exact xi_of_critical_zeta_neg (hzeros i)
    · exact xi_of_critical_zeta (hzeros i)
  let f : (Bool × Fin n) ↪ Zero :=
    ⟨fun a => ⟨vals a, hz a⟩, fun _ _ h => distinct_conjugate_pairs hpos hinj (congrArg Subtype.val h)⟩
  have hterm (a : Bool × Fin n) : normalizedScore y k (f a) =
      normalizedScore y k (critical (t a.2)) := by
    rcases a with ⟨b, i⟩
    cases b
    · exact normalized_neg y k (t i)
    · rfl
  refine ⟨Finset.univ.map f, ?_⟩
  rw [Finset.sum_map]
  simp only [hterm, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_ofNat]

/-- Pair the enclosed zero ordinates with their conjugates and sum the row bounds. -/
theorem pairScore_lower {n : ℕ} {t : Fin n → ℝ} {lo hi : Fin n → ℚ} {u k : ℚ}
    (rows : Fin n → Row) (hcheck : ∀ i, (rows i).Check (lo i) (hi i) u k)
    (hbracket : ∀ i, (lo i : ℝ) ≤ t i ∧ t i ≤ (hi i : ℝ))
    (hinj : Function.Injective t) (hzeros : ∀ i, riemannZeta (critical (t i)) = 0)
    {y radius : ℝ} (hradius : |Real.log y - (u : ℝ)| ≤ radius) :
    ∃ F : Finset Zero,
      2 * ((∑ i, ((rows i).lower : ℝ)) - (n : ℝ) * radius) ≤
        ∑ ρ ∈ F, normalizedScore y (k : ℝ) ρ := by
  have hp (i : Fin n) : 0 < t i := by
    have h : 0 < (lo i : ℝ) := by exact_mod_cast (hcheck i).2.1
    exact h.trans_le (hbracket i).1
  obtain ⟨F, hF⟩ := pairScore_sum hp hinj hzeros y k
  refine ⟨F, ?_⟩
  rw [← hF]
  have hterm (i : Fin n) : ((rows i).lower : ℝ) - radius ≤
      normalizedScore y (k : ℝ) (critical (t i)) :=
    (sub_le_sub_left hradius _).trans (Row.score_lower (hcheck i) (hbracket i).1 (hbracket i).2)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  exact mul_le_mul_of_nonneg_left hsum (by norm_num)

#print axioms Row.sine_le
#print axioms Row.score_lower
#print axioms pairScore_sum
#print axioms pairScore_lower

end MertensKernel.Phase
