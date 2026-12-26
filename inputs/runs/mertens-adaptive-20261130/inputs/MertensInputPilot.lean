import MertensInputMoments
import AdaptiveZeros065473

/-! Numerically enclosed FFT inputs for eight genuine high zeta zeros. -/

namespace MertensAdaptive.Input.Pilot

open MertensZeroReplay
open scoped BigOperators

abbrev count := 8
abbrev length := 128
abbrev scale : ℕ := 2^60
abbrev base : ℚ := 32
abbrev phaseDegree := 16

private def embed (i : Fin count) : Fin AdaptiveZeros065473.rows.length :=
  ⟨i, Nat.lt_of_lt_of_le i.isLt (by decide)⟩

private def bracket (i : Fin count) : Bracket :=
  AdaptiveZeros065473.rows[embed i]

noncomputable def ordinate (i : Fin count) : ℝ :=
  AdaptiveZeros065473.certified.ordinate (embed i)

def row (i : Fin count) : Row :=
  let br := bracket i
  let s : Interval := ⟨(br.lo : ℚ)/100000000, (br.hi : ℚ)/100000000⟩
  let m := (⌊s.mid / fftPiLo + 1/2⌋ : ℤ).toNat
  let q := (⌊s.mid * base * 2 / fftPiLo + 1/2⌋ : ℤ).toNat
  ⟨s, m, q⟩

theorem bracket_holds (i : Fin count) : (row i).ordinate.Holds (ordinate i) := by
  have h := AdaptiveZeros065473.certified.ordinate_mem (embed i)
  change (bracket i).lower < ordinate i ∧ ordinate i < (bracket i).upper at h
  rw [Bracket.lower_eq, Bracket.upper_eq] at h
  unfold Interval.Holds row
  push_cast
  exact ⟨h.1.le, h.2.le⟩

theorem ordinate_zero (i : Fin count) :
    riemannZeta (1 / 2 + Complex.I * ordinate i) = 0 :=
  AdaptiveZeros065473.certified.zeta_zero (embed i)

theorem ordinate_pos (i : Fin count) : 0 < ordinate i :=
  AdaptiveZeros065473.certified.ordinate_pos (embed i)

theorem ordinate_strictMono : StrictMono ordinate := by
  intro i j hij
  exact AdaptiveZeros065473.certified.strictMono (show embed i < embed j from hij)

set_option maxHeartbeats 3000000 in
theorem phase_checks : ∀ i : Fin count, (row i).Check base := by decide +kernel

set_option maxHeartbeats 3000000 in
theorem residual_checks : ∀ i : Fin count, (row i).ResidualCheck piBounds (8/5) := by
  decide +kernel

theorem residual_le (i : Fin count) : |ordinate i - ((row i).bin : ℝ)*Real.pi| ≤ 8/5 := by
  simpa using Row.absResidual_le (residual_checks i) (bracket_holds i) piBounds_holds

private theorem occupied_bins : ∀ i : Fin count,
    (row i).bin % length = 94 ∨ (row i).bin % length = 95 := by decide +kernel

private theorem empty_bucket {q : ℕ} (hq : ¬ (q = 94 ∨ q = 95)) :
    bucketFiber row length q = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i h
  have hslot := (Finset.mem_filter.mp h).2
  rw [← hslot] at hq
  exact hq (occupied_bins i)

/-- The computed pilot occupies two bins. All other centers are the fixed-point zero. -/
def center (j q : ℕ) : Fixed :=
  if q = 94 ∨ q = 95 then bucketCenter row scale phaseDegree piBounds base length j q else
    ⟨0, 0⟩

def error (j q : ℕ) : ℚ :=
  if q = 94 ∨ q = 95 then bucketRadius row scale phaseDegree piBounds base length j q else 0

theorem center_eq (j q : ℕ) :
    center j q = bucketCenter row scale phaseDegree piBounds base length j q := by
  unfold center
  split_ifs with h
  · rfl
  · simp [bucketCenter, empty_bucket h, fixedFinsetSum]

theorem error_eq (j q : ℕ) :
    error j q = bucketRadius row scale phaseDegree piBounds base length j q := by
  unfold error
  split_ifs with h
  · rfl
  · simp [bucketRadius, empty_bucket h]

noncomputable def exactMoment (j q : ℕ) : ℂ :=
  bucketExact row ordinate Real.pi base length j q

theorem moment_error (j q : ℕ) :
    ‖exactMoment j q - (center j q).value scale‖ ≤ (error j q : ℝ) := by
  rw [center_eq, error_eq]
  exact bucket_error (by decide) (by decide) phase_checks bracket_holds piBounds_holds length j q

#print axioms ordinate_zero
#print axioms phase_checks
#print axioms residual_le
#print axioms moment_error

end MertensAdaptive.Input.Pilot
