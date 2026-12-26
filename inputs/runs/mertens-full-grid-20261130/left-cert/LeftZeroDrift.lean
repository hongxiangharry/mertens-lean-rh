module
public import LeftScreenCoverage
public import ScreenAmplitudePhase
@[expose] public section

namespace MertensFullGrid.LeftCert

open Complex MertensZeroReplay MertensFullGrid.TiltedKernel
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- Integer upper bound (in units of `10^(-12)`) on the midpoint-to-exact drift
for a bracket `r` at any `|u| ≤ 32`. -/
def bracketDriftUnits (r : Bracket) : Nat :=
  ((r.hi - r.lo) * 65 * 10 ^ 12) / (2 * r.lo) + 1

def bracketInRange (r : Bracket) : Bool :=
  decide (1000000000 ≤ r.lo ∧ r.lo < r.hi ∧ r.hi ≤ 113249065900000)

theorem bracket_phase_drift_le {r : Bracket} {g u : ℝ}
    (hr : bracketInRange r = true)
    (hg : g ∈ Set.Ioo r.lower r.upper)
    (hu : |u| ≤ 32) :
    ‖pairedValue 0.00000486 u g -
      amplitudePolynomial 0.00000486 ((r.lower + r.upper) / 2) 40 *
        Complex.exp (((((r.lower + r.upper) / 2) * u : ℝ) : ℂ) * I)‖ ≤
      (bracketDriftUnits r : ℝ) / 10 ^ 12 + 1e-17 := by
  simp only [bracketInRange, decide_eq_true_eq] at hr
  obtain ⟨hloN, hltN, hhiN⟩ := hr
  have hlow : (10 : ℝ) ≤ r.lower := by
    rw [Bracket.lower_eq]
    have : (1000000000 : ℝ) ≤ r.lo := by exact_mod_cast hloN
    linarith only [this]
  have hupp : r.upper ≤ (1200000 : ℝ) := by
    rw [Bracket.upper_eq]
    have : (r.hi : ℝ) ≤ 113249065900000 := by exact_mod_cast hhiN
    linarith only [this]
  set h : ℝ := (r.lower + r.upper) / 2
  have hmidlo : r.lower ≤ h := by dsimp [h]; linarith only [hg.1, hg.2]
  have hmidhi : h ≤ r.upper := by dsimp [h]; linarith only [hg.1, hg.2]
  have hsp := screen_amplitude_phase_polynomial
    (g := g) (h := h) (u := u) (m := r.lower)
    (by linarith only [hlow]) hg.1.le hmidlo (hlow.trans hmidlo) (hmidhi.trans hupp)
  have hdist : 2 * |g - h| ≤ r.upper - r.lower := by
    have h1 : |g - h| ≤ (r.upper - r.lower) / 2 :=
      abs_le.mpr ⟨by dsimp [h]; linarith only [hg.1, hg.2], by dsimp [h]; linarith only [hg.1, hg.2]⟩
    linarith only [h1]
  have hcoef : (|u| + 2 * ((2 / 5) * (0.00000486 : ℝ))) / r.lower + 1 / r.lower ^ 2 ≤
      32.5 / r.lower := by
    have hinv : 1 / r.lower ^ 2 ≤ 0.1 / r.lower := by
      rw [div_le_div_iff₀ (by positivity) (by linarith only [hlow])]
      nlinarith only [hlow]
    have hnum : (|u| + 2 * ((2 / 5) * (0.00000486 : ℝ))) / r.lower ≤ 32.4 / r.lower :=
      div_le_div_of_nonneg_right (by linarith only [hu]) (by linarith only [hlow])
    have hsum : 32.4 / r.lower + 0.1 / r.lower = 32.5 / r.lower := by ring
    linarith only [hinv, hnum, hsum]
  have hratio : (r.upper - r.lower) * (32.5 / r.lower) ≤ (bracketDriftUnits r : ℝ) / 10 ^ 12 := by
    have hr_pos : (0 : ℝ) < r.lo := by
      have : (1000000000 : ℝ) ≤ r.lo := by exact_mod_cast hloN
      linarith only [this]
    have heq : (r.upper - r.lower) * (32.5 / r.lower) =
        (((r.hi - r.lo : ℕ) : ℝ) * 65) / (2 * (r.lo : ℝ)) := by
      rw [Bracket.lower_eq, Bracket.upper_eq, Nat.cast_sub hltN.le]
      field_simp [hr_pos.ne']
      ring
    rw [heq]
    have hnat : (r.hi - r.lo) * 65 * 10 ^ 12 < bracketDriftUnits r * (2 * r.lo) := by
      unfold bracketDriftUnits
      have hpos : 0 < 2 * r.lo := by omega
      have hdm := Nat.div_add_mod ((r.hi - r.lo) * 65 * 10 ^ 12) (2 * r.lo)
      have hmod := Nat.mod_lt ((r.hi - r.lo) * 65 * 10 ^ 12) hpos
      nlinarith only [hdm, hmod]
    have hnatR : (((r.hi - r.lo) * 65 * 10 ^ 12 : ℕ) : ℝ) ≤
        (bracketDriftUnits r : ℝ) * ((2 * r.lo : ℕ) : ℝ) := by exact_mod_cast hnat.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast at hnatR
    linarith only [hnatR]
  have hmul : 2 * |g - h| * ((|u| + 2 * ((2 / 5) * (0.00000486 : ℝ))) / r.lower + 1 / r.lower ^ 2) ≤
      (r.upper - r.lower) * (32.5 / r.lower) :=
    mul_le_mul hdist hcoef (by positivity) (by linarith only [hg.1, hg.2])
  linarith only [hsp, hmul, hratio]

theorem bracket_upper_le_screenHeight {r : Bracket} (hr : bracketInRange r = true) :
    r.upper ≤ Cutoff1240000.screenHeight := by
  simp only [bracketInRange, decide_eq_true_eq] at hr
  rw [Bracket.upper_eq]
  have : (r.hi : ℝ) ≤ 113249065900000 := by exact_mod_cast hr.2.2
  norm_num [Cutoff1240000.screenHeight]
  linarith only [this]

theorem list_take_drop_append {α : Type*} (xs : List α) (i n m : Nat) :
    (xs.drop i).take n ++ (xs.drop (i + n)).take m = (xs.drop i).take (n + m) := by
  rw [← List.drop_drop, ← List.take_add]

theorem list_take_drop_sub {α : Type*} (pre mid post : List α) (off cnt : Nat)
    (hoff : off + cnt ≤ mid.length) :
    ((pre ++ mid ++ post).drop (pre.length + off)).take cnt = (mid.drop off).take cnt := by
  rw [List.append_assoc, List.drop_append]
  have h1 : pre.drop (pre.length + off) = [] := List.drop_eq_nil_of_le (Nat.le_add_right _ _)
  rw [h1, List.nil_append, show pre.length + off - pre.length = off by omega]
  rw [List.drop_append_of_le_length (by omega : off ≤ mid.length)]
  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]

#print axioms bracket_phase_drift_le
#print axioms bracket_upper_le_screenHeight
#print axioms list_take_drop_append
#print axioms list_take_drop_sub

end MertensFullGrid.LeftCert
