import MertensTwiddleTable

/-! Rational interval construction of the complex moments fed to the FFT. -/

namespace MertensAdaptive.Input

open MertensKernel.Phase Complex
open scoped BigOperators

structure Interval where
  lo : ℚ
  hi : ℚ

def Interval.Holds (s : Interval) (x : ℝ) : Prop :=
  (s.lo : ℝ) ≤ x ∧ x ≤ (s.hi : ℝ)

def Interval.mid (s : Interval) : ℚ := (s.lo+s.hi)/2
def Interval.radius (s : Interval) : ℚ := (s.hi-s.lo)/2

theorem Interval.close_mid {s : Interval} {x : ℝ} (hx : s.Holds x) :
    |x-(s.mid : ℝ)| ≤ (s.radius : ℝ) := by
  obtain ⟨hl, hu⟩ := hx
  apply abs_le.mpr
  simp only [Interval.mid, Interval.radius, Rat.cast_add, Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat]
  constructor <;> linarith only [hl, hu]

def Interval.point (x : ℚ) : Interval := ⟨x, x⟩

theorem Interval.point_holds (x : ℚ) : (point x).Holds (x : ℝ) :=
  ⟨le_rfl, le_rfl⟩

def Interval.mul (s t : Interval) : Interval :=
  ⟨min (min (s.lo*t.lo) (s.lo*t.hi)) (min (s.hi*t.lo) (s.hi*t.hi)),
   max (max (s.lo*t.lo) (s.lo*t.hi)) (max (s.hi*t.lo) (s.hi*t.hi))⟩

theorem Interval.mul_holds {s t : Interval} {x y : ℝ} (hx : s.Holds x) (hy : t.Holds y) :
    (s.mul t).Holds (x*y) := by
  obtain ⟨hxlo, hxhi⟩ := hx
  obtain ⟨hylo, hyhi⟩ := hy
  simp only [Interval.Holds, Interval.mul, Rat.cast_min, Rat.cast_max, Rat.cast_mul]
  constructor
  · rcases le_or_gt 0 y with hy | hy
    · have h := mul_le_mul_of_nonneg_right hxlo hy
      rcases le_or_gt 0 (s.lo : ℝ) with hs | hs
      · exact (min_le_left _ _).trans ((min_le_left _ _).trans
          ((mul_le_mul_of_nonneg_left hylo hs).trans h))
      · exact (min_le_left _ _).trans ((min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_left hyhi hs.le).trans h))
    · have h := mul_le_mul_of_nonpos_right hxhi hy.le
      rcases le_or_gt 0 (s.hi : ℝ) with hs | hs
      · exact (min_le_right _ _).trans ((min_le_left _ _).trans
          ((mul_le_mul_of_nonneg_left hylo hs).trans h))
      · exact (min_le_right _ _).trans ((min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_left hyhi hs.le).trans h))
  · rcases le_or_gt 0 y with hy | hy
    · have h := mul_le_mul_of_nonneg_right hxhi hy
      rcases le_or_gt 0 (s.hi : ℝ) with hs | hs
      · exact h.trans ((mul_le_mul_of_nonneg_left hyhi hs).trans
          ((le_max_right _ _).trans (le_max_right _ _)))
      · exact h.trans ((mul_le_mul_of_nonpos_left hylo hs.le).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    · have h := mul_le_mul_of_nonpos_right hxlo hy.le
      rcases le_or_gt 0 (s.lo : ℝ) with hs | hs
      · exact h.trans ((mul_le_mul_of_nonneg_left hyhi hs).trans
          ((le_max_right _ _).trans (le_max_left _ _)))
      · exact h.trans ((mul_le_mul_of_nonpos_left hylo hs.le).trans
          ((le_max_left _ _).trans (le_max_left _ _)))

def Interval.pow (s : Interval) : ℕ → Interval
  | 0 => point 1
  | j+1 => (s.pow j).mul s

theorem Interval.pow_holds {s : Interval} {x : ℝ} (hx : s.Holds x) (j : ℕ) :
    (s.pow j).Holds (x^j) := by
  induction j with
  | zero => simpa [Interval.pow] using point_holds 1
  | succ j ih => simpa only [Interval.pow, pow_succ] using mul_holds ih hx

def Interval.reciprocal (s : Interval) : Interval := ⟨1/s.hi, 1/s.lo⟩

theorem Interval.reciprocal_holds {s : Interval} {x : ℝ} (hpos : 0 < s.lo)
    (hx : s.Holds x) : s.reciprocal.Holds (1/x) := by
  have hpos' : (0 : ℝ) < (s.lo : ℝ) := by exact_mod_cast hpos
  simp only [Interval.Holds, Interval.reciprocal, Rat.cast_div, Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (hpos'.trans_le hx.1) hx.2,
    one_div_le_one_div_of_le hpos' hx.1⟩

structure Row where
  ordinate : Interval
  bin : ℕ
  quarters : ℕ

def piBounds : Interval := ⟨fftPiLo, fftPiHi⟩

theorem piBounds_holds : piBounds.Holds Real.pi := ⟨fftPiLo_le, le_fftPiHi⟩

def Row.phaseInterval (r : Row) (b : ℚ) : Interval :=
  ⟨r.ordinate.lo*b - (r.quarters : ℚ)*fftPiHi/2,
   r.ordinate.hi*b - (r.quarters : ℚ)*fftPiLo/2⟩

def Row.Check (r : Row) (b : ℚ) : Prop :=
  0 < r.ordinate.lo ∧ 0 ≤ b ∧ |(r.phaseInterval b).mid| ≤ 1

instance (r : Row) (b : ℚ) : Decidable (r.Check b) := by
  unfold Row.Check
  infer_instance

theorem Row.phaseInterval_holds {r : Row} {γ : ℝ} {b : ℚ}
    (hb : 0 ≤ b) (hγ : r.ordinate.Holds γ) :
    (r.phaseInterval b).Holds (γ*(b : ℝ) - (r.quarters : ℝ)*Real.pi/2) := by
  have hb' : 0 ≤ (b : ℝ) := by exact_mod_cast hb
  have hn : 0 ≤ (r.quarters : ℝ) := by positivity
  constructor
  · change ((r.ordinate.lo*b - (r.quarters : ℚ)*fftPiHi/2 : ℚ) : ℝ) ≤ _
    push_cast
    exact sub_le_sub (mul_le_mul_of_nonneg_right hγ.1 hb')
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le_fftPiHi hn) (by norm_num))
  · change _ ≤ ((r.ordinate.hi*b - (r.quarters : ℚ)*fftPiLo/2 : ℚ) : ℝ)
    push_cast
    exact sub_le_sub (mul_le_mul_of_nonneg_right hγ.2 hb')
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left fftPiLo_le hn) (by norm_num))

private theorem unitPhase_nat_mul (n : ℕ) (s : ℝ) :
    unitPhase ((n : ℝ)*s) = unitPhase s ^ n := by
  unfold unitPhase
  rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_nat_mul]

private theorem unitPhase_quarter (n : ℕ) : unitPhase ((n : ℝ)*Real.pi/2) = I^n := by
  rw [mul_div_assoc, unitPhase_nat_mul]
  have h : unitPhase (Real.pi/2) = I := by
    simp [unitPhase, Complex.exp_pi_div_two_mul_I]
  rw [h]

def quarterRat (n : ℕ) : ComplexRat := ratComplexPow ratComplexI (n % 4)

theorem quarterRat_correct (n : ℕ) : (quarterRat n).toComplex = I^n := by
  have hI : I^4 = 1 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]
    norm_num
  unfold quarterRat
  rw [ratComplex_pow, ratComplex_I]
  calc
    _ = I^(n%4)*(I^4)^(n/4) := by rw [hI, one_pow, mul_one]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

def Row.phaseRat (r : Row) (d : ℕ) (b : ℚ) : ComplexRat :=
  (phaseTaylorRat ((r.phaseInterval b).mid) d).mul (quarterRat r.quarters)

def taylorBound (d : ℕ) (R : ℚ) : ℚ :=
  R^d * ((d.succ : ℚ) * ((d.factorial : ℚ)*(d : ℚ))⁻¹)

theorem taylorBound_cast (d : ℕ) (R : ℚ) :
    (taylorBound d R : ℝ) = taylorAllowance d (R : ℝ) := by
  simp [taylorBound, taylorAllowance]

def Row.phaseRadius (r : Row) (d : ℕ) (b : ℚ) : ℚ :=
  2 * (r.phaseInterval b).radius + taylorBound d |(r.phaseInterval b).mid|

theorem Row.phase_error {r : Row} {γ : ℝ} {b : ℚ} {d : ℕ} (hd : 0 < d)
    (hc : r.Check b) (hγ : r.ordinate.Holds γ) :
    ‖unitPhase (γ*(b : ℝ)) - (r.phaseRat d b).toComplex‖ ≤ (r.phaseRadius d b : ℝ) := by
  let a : ℝ := γ*(b : ℝ) - (r.quarters : ℝ)*Real.pi/2
  let q : ℚ := (r.phaseInterval b).mid
  have hq : |(q : ℝ)| ≤ 1 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hc.2.2
    push_cast at h
    exact h
  have hnear : |a-(q : ℝ)| ≤ ((r.phaseInterval b).radius : ℝ) :=
    Interval.close_mid (r.phaseInterval_holds hc.2.1 hγ)
  have hdrift := (unitPhase_drift a (q : ℝ)).trans
    (mul_le_mul_of_nonneg_left hnear (by norm_num : (0 : ℝ) ≤ 2))
  have htay := unitPhase_taylor_error hd (s := (q : ℝ)) le_rfl hq
  have h := norm_sub_chain hdrift htay
  have ha : unitPhase (γ*(b : ℝ)) = unitPhase a * I^r.quarters := by
    rw [← unitPhase_quarter, ← unitPhase_add]
    congr 1
    dsimp [a]
    ring
  unfold Row.phaseRat Row.phaseRadius
  rw [ha, ratComplex_mul, quarterRat_correct, phaseTaylorRat_correct, ← sub_mul, norm_mul]
  simp only [norm_pow, Complex.norm_I, one_pow, mul_one, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, taylorBound_cast, Rat.cast_abs]
  exact h

def Row.residual (r : Row) (spacing : Interval) : Interval :=
  ⟨r.ordinate.lo - (r.bin : ℚ)*spacing.hi, r.ordinate.hi - (r.bin : ℚ)*spacing.lo⟩

theorem Row.residual_holds {r : Row} {spacing : Interval} {γ δ : ℝ}
    (hγ : r.ordinate.Holds γ) (hδ : spacing.Holds δ) :
    (r.residual spacing).Holds (γ-(r.bin : ℝ)*δ) := by
  have hn : 0 ≤ (r.bin : ℝ) := by positivity
  constructor
  · change ((r.ordinate.lo - (r.bin : ℚ)*spacing.hi : ℚ) : ℝ) ≤ _
    push_cast
    exact sub_le_sub hγ.1 (mul_le_mul_of_nonneg_left hδ.2 hn)
  · change _ ≤ ((r.ordinate.hi - (r.bin : ℚ)*spacing.lo : ℚ) : ℝ)
    push_cast
    exact sub_le_sub hγ.2 (mul_le_mul_of_nonneg_left hδ.1 hn)

def Row.amplitude (r : Row) (spacing : Interval) (j : ℕ) : Interval :=
  (((r.residual spacing).pow j).mul r.ordinate.reciprocal).mul
    (Interval.point (1/(j.factorial : ℚ)))

theorem Row.amplitude_holds {r : Row} {spacing : Interval} {γ δ : ℝ}
    (hpos : 0 < r.ordinate.lo) (hγ : r.ordinate.Holds γ) (hδ : spacing.Holds δ) (j : ℕ) :
    (r.amplitude spacing j).Holds ((1/γ) * (γ-(r.bin : ℝ)*δ)^j/(j.factorial : ℝ)) := by
  have h := Interval.mul_holds
    (Interval.mul_holds (Interval.pow_holds (Row.residual_holds hγ hδ) j)
      (Interval.reciprocal_holds hpos hγ)) (Interval.point_holds (1/(j.factorial : ℚ)))
  change (r.amplitude spacing j).Holds _ at h
  have hcast : (↑(1/(j.factorial : ℚ)) : ℝ) = 1/(j.factorial : ℝ) := by push_cast; rfl
  rw [hcast] at h
  convert h using 1
  ring

/-- The exact moment in the Taylor expansion for one enclosed ordinate and one bin. -/
noncomputable def momentExact (γ spacing : ℝ) (b : ℚ) (bin j : ℕ) : ℂ :=
  ((1/γ : ℝ) : ℂ) * unitPhase (γ*(b : ℝ)) *
    (((((γ-(bin : ℝ)*spacing : ℝ) : ℂ) * I)^j) / (j.factorial : ℂ))

def Row.momentRat (r : Row) (d : ℕ) (spacing : Interval) (b : ℚ) (j : ℕ) : ComplexRat :=
  ratComplexScale (r.amplitude spacing j).mid ((r.phaseRat d b).mul (quarterRat j))

def Row.momentCenter (r : Row) (scale d : ℕ) (spacing : Interval) (b : ℚ) (j : ℕ) : Fixed :=
  roundFixed scale (r.momentRat d spacing b j)

def Row.momentRadius (r : Row) (scale d : ℕ) (spacing : Interval) (b : ℚ) (j : ℕ) : ℚ :=
  (r.amplitude spacing j).radius + |(r.amplitude spacing j).mid| * r.phaseRadius d b +
    1/(scale : ℚ)

/-- The rounded row provably encloses the complex moment for every compatible ordinate. -/
theorem Row.moment_error {r : Row} {spacing : Interval} {γ δ : ℝ} {b : ℚ} {scale d : ℕ}
    (hs : 0 < scale) (hd : 0 < d) (hc : r.Check b)
    (hγ : r.ordinate.Holds γ) (hδ : spacing.Holds δ) (j : ℕ) :
    ‖momentExact γ δ b r.bin j - (r.momentCenter scale d spacing b j).value scale‖ ≤
      (r.momentRadius scale d spacing b j : ℝ) := by
  let A : ℝ := (1/γ) * (γ-(r.bin : ℝ)*δ)^j / (j.factorial : ℝ)
  let a : ℝ := (r.amplitude spacing j).mid
  let p : ℂ := unitPhase (γ*(b : ℝ)) * I^j
  let P : ℂ := (r.phaseRat d b).toComplex * I^j
  have hp : ‖p‖ = 1 := by simp [p, norm_pow]
  have hphase : ‖p-P‖ ≤ (r.phaseRadius d b : ℝ) := by
    simpa [p, P, ← sub_mul, norm_mul, norm_pow] using Row.phase_error hd hc hγ
  have hamp : |A-a| ≤ ((r.amplitude spacing j).radius : ℝ) :=
    Interval.close_mid (Row.amplitude_holds hc.1 hγ hδ j)
  have he : momentExact γ δ b r.bin j = (A : ℂ)*p := by
    unfold momentExact
    dsimp [A, p]
    push_cast
    rw [mul_pow]
    ring
  have he' : (r.momentRat d spacing b j).toComplex = (a : ℂ)*P := by
    simp [Row.momentRat, ratComplex_scale, ratComplex_mul, quarterRat_correct, a, P]
  have hm : ‖(A : ℂ)*p - (a : ℂ)*P‖ ≤
      ((r.amplitude spacing j).radius : ℝ) + |a| * (r.phaseRadius d b : ℝ) := by
    rw [show (A : ℂ)*p - (a : ℂ)*P = ((A : ℂ)-(a : ℂ))*p + (a : ℂ)*(p-P) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul ((A : ℂ)-(a : ℂ)) p, hp, mul_one, norm_mul (a : ℂ) (p-P),
      ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add hamp (mul_le_mul_of_nonneg_left hphase (abs_nonneg a))
  have hr := roundComplex_error hs (r.momentRat d spacing b j)
  rw [← roundFixed_value, he'] at hr
  rw [he]
  unfold Row.momentCenter Row.momentRadius
  push_cast
  exact norm_sub_chain hm hr

def Row.ResidualCheck (r : Row) (spacing : Interval) (cap : ℚ) : Prop :=
  -cap ≤ (r.residual spacing).lo ∧ (r.residual spacing).hi ≤ cap

instance (r : Row) (spacing : Interval) (cap : ℚ) : Decidable (r.ResidualCheck spacing cap) := by
  unfold Row.ResidualCheck
  infer_instance

theorem Row.absResidual_le {r : Row} {spacing : Interval} {γ δ : ℝ} {cap : ℚ}
    (hc : r.ResidualCheck spacing cap) (hγ : r.ordinate.Holds γ) (hδ : spacing.Holds δ) :
    |γ-(r.bin : ℝ)*δ| ≤ (cap : ℝ) := by
  have h := Row.residual_holds hγ hδ
  have hl : -(cap : ℝ) ≤ ((r.residual spacing).lo : ℝ) := by exact_mod_cast hc.1
  have hu : ((r.residual spacing).hi : ℝ) ≤ (cap : ℝ) := by exact_mod_cast hc.2
  exact abs_le.mpr ⟨hl.trans h.1, h.2.trans hu⟩

def fixedFinsetSum {ι : Type*} (s : Finset ι) (a : ι → Fixed) : Fixed :=
  ⟨∑ i ∈ s, (a i).re, ∑ i ∈ s, (a i).im⟩

theorem fixedFinsetSum_value {ι : Type*} (s : Finset ι) (a : ι → Fixed) (scale : ℕ) :
    (fixedFinsetSum s a).value scale = ∑ i ∈ s, (a i).value scale := by
  apply Complex.ext
  · change ((∑ i ∈ s, (a i).re : ℤ) : ℝ) / (scale : ℝ) = _
    simp [Fixed.value, Finset.sum_div]
  · change ((∑ i ∈ s, (a i).im : ℤ) : ℝ) / (scale : ℝ) = _
    simp [Fixed.value, Finset.sum_div]

def bucketFiber {n : ℕ} (rows : Fin n → Row) (length bucket : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (rows i).bin % length = bucket)

def bucketCenter {n : ℕ} (rows : Fin n → Row) (scale d : ℕ)
    (spacing : Interval) (b : ℚ) (length j bucket : ℕ) : Fixed :=
  fixedFinsetSum (bucketFiber rows length bucket) (fun i =>
    (rows i).momentCenter scale d spacing b j)

def bucketRadius {n : ℕ} (rows : Fin n → Row) (scale d : ℕ)
    (spacing : Interval) (b : ℚ) (length j bucket : ℕ) : ℚ :=
  ∑ i ∈ bucketFiber rows length bucket, (rows i).momentRadius scale d spacing b j

noncomputable def bucketExact {n : ℕ} (rows : Fin n → Row) (ordinates : Fin n → ℝ)
    (δ : ℝ) (b : ℚ) (length j bucket : ℕ) : ℂ :=
  ∑ i ∈ bucketFiber rows length bucket, momentExact (ordinates i) δ b (rows i).bin j

/-- The grouped fixed-point centers sum exactly within each modulo bucket. -/
theorem bucket_error {n scale d : ℕ} {rows : Fin n → Row} {ordinates : Fin n → ℝ}
    {spacing : Interval} {δ : ℝ} {b : ℚ}
    (hs : 0 < scale) (hd : 0 < d) (hcheck : ∀ i, (rows i).Check b)
    (hγ : ∀ i, (rows i).ordinate.Holds (ordinates i)) (hδ : spacing.Holds δ)
    (length j bucket : ℕ) :
    ‖bucketExact rows ordinates δ b length j bucket -
      (bucketCenter rows scale d spacing b length j bucket).value scale‖ ≤
        (bucketRadius rows scale d spacing b length j bucket : ℝ) := by
  unfold bucketExact bucketCenter bucketRadius
  rw [fixedFinsetSum_value, ← Finset.sum_sub_distrib]
  push_cast
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ =>
    Row.moment_error hs hd (hcheck i) (hγ i) hδ j))

/-- The exact norm is the absolute value of the real moment amplitude. -/
theorem momentExact_norm (γ δ : ℝ) (b : ℚ) (bin j : ℕ) :
    ‖momentExact γ δ b bin j‖ = |(1/γ) * (γ-(bin : ℝ)*δ)^j/(j.factorial : ℝ)| := by
  unfold momentExact
  rw [norm_mul, norm_mul, norm_unitPhase, mul_one, norm_div,
    norm_pow, norm_mul, norm_I, mul_one]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  simp only [Complex.norm_natCast, abs_div, abs_mul, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j.factorial)]
  ring

def Row.momentMajorant (r : Row) (spacing : Interval) (j : ℕ) : ℚ :=
  max |(r.amplitude spacing j).lo| |(r.amplitude spacing j).hi|

theorem Row.moment_norm_le {r : Row} {spacing : Interval} {γ δ : ℝ} {b : ℚ}
    (hc : r.Check b) (hγ : r.ordinate.Holds γ) (hδ : spacing.Holds δ) (j : ℕ) :
    ‖momentExact γ δ b r.bin j‖ ≤ (r.momentMajorant spacing j : ℝ) := by
  have h := Row.amplitude_holds hc.1 hγ hδ j
  rw [momentExact_norm]
  simp only [Row.momentMajorant, Rat.cast_max, Rat.cast_abs]
  apply abs_le.mpr
  have hlo := le_max_left |((r.amplitude spacing j).lo : ℝ)| |((r.amplitude spacing j).hi : ℝ)|
  have hhi := le_max_right |((r.amplitude spacing j).lo : ℝ)| |((r.amplitude spacing j).hi : ℝ)|
  exact ⟨((neg_le_neg hlo).trans (neg_abs_le _)).trans h.1,
    h.2.trans ((le_abs_self _).trans hhi)⟩

/-- A bound by the sum of all per-row majorants holds uniformly over bins. -/
theorem bucket_norm_le {n : ℕ} {rows : Fin n → Row} {ordinates : Fin n → ℝ}
    {spacing : Interval} {δ : ℝ} {b : ℚ}
    (hcheck : ∀ i, (rows i).Check b)
    (hγ : ∀ i, (rows i).ordinate.Holds (ordinates i)) (hδ : spacing.Holds δ)
    (length j bucket : ℕ) :
    ‖bucketExact rows ordinates δ b length j bucket‖ ≤
      ((∑ i, (rows i).momentMajorant spacing j : ℚ) : ℝ) := by
  unfold bucketExact
  push_cast
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ =>
    Row.moment_norm_le (hcheck i) (hγ i) hδ j)).trans ?_)
  rw [bucketFiber, Finset.sum_filter]
  refine Finset.sum_le_sum (fun i _ => ?_)
  split_ifs
  · rfl
  · unfold Row.momentMajorant
    positivity

#print axioms Row.moment_error
#print axioms bucket_error
#print axioms bucket_norm_le

end MertensAdaptive.Input
