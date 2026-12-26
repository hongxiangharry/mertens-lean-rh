import FixedRadix
import MertensTwiddleTable

namespace MertensAdaptive

open MertensKernel.Phase Complex

/-- One generated table per level in memory. All input vectors share this table. -/
def twiddles (s d : ℕ) : Array (Array Fixed) :=
  Array.ofFn (n := d) (fun l => twiddleArray s l)

def evaluate (s d : ℕ) (a : Array Fixed) : Array Fixed :=
  let powers := twiddles s d
  fft s (fun l j => (powers.getD l #[]).getD j default) d (fun j => a.getD j default)

@[simp] theorem evaluate_size (s d : ℕ) (a : Array Fixed) : (evaluate s d a).size = 2^d := by
  simp [evaluate]

def within (cap : ℕ) (a : Array Fixed) : Bool :=
  a.all (fun x => decide (x.re.natAbs + x.im.natAbs ≤ cap))

theorem norm_of_within {s cap : ℕ} (hs : 0 < s) {a : Array Fixed}
    (h : within cap a = true) {j : ℕ} (hj : j < a.size) :
    ‖(a.getD j default).value s‖ ≤ (cap : ℝ)/s := by
  have ha := of_decide_eq_true (Array.all_eq_true.mp h j hj)
  rw [← Array.getElem_eq_getD (h := hj) default]
  have hr : 0 < (s : ℝ) := by exact_mod_cast hs
  have ha' : |(a[j].re : ℝ)| + |(a[j].im : ℝ)| ≤ (cap : ℝ) := by
    have hcast : (((a[j].re.natAbs + a[j].im.natAbs : ℕ) : ℝ)) ≤ (cap : ℝ) :=
      (Nat.cast_le (α := ℝ)).2 ha
    simpa only [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs] using hcast
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Fixed.value, abs_div, abs_of_pos hr, ← add_div]
  exact div_le_div_of_nonneg_right ha' hr.le

#print axioms norm_of_within

noncomputable def tableError (s d : ℕ) : ℝ := (2 : ℝ)^d * (6 / (s : ℝ))

theorem evaluate_error {s d : ℕ} (hs : 0 < s) (hcap : s ≤ 2^60)
    (hsmall : 6*2^d ≤ s) (a : Array Fixed) (f : ℕ → ℂ) {ei M : ℝ}
    (hi : ∀ j < 2^d, ‖f j - (a.getD j default).value s‖ ≤ ei)
    (hM : ∀ j < 2^d, ‖f j‖ ≤ M) {j : ℕ} (hj : j < 2^d) :
    ‖radixDFT (2^d) (root d) f j - ((evaluate s d a).getD j default).value s‖ ≤
      error s ei (tableError s d) M d := by
  unfold evaluate
  refine fft_error hs _ d f (fun j => a.getD j default) ?_ hi hM j hj
  intro l hl k hk
  have hk' : k < (twiddleArray s l).size := by simpa using hk
  have hpow : 2^l ≤ 2^d := Nat.pow_le_pow_right (by decide) hl.le
  have hK : (k : ℝ) ≤ (2 : ℝ)^d := by
    exact_mod_cast (hk.le.trans hpow)
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs
  have hbound : (2 : ℝ)^d * (6 / (s : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hsr, mul_comm]
    exact_mod_cast hsmall
  have hmono : (k : ℝ) * (6 / (s : ℝ)) ≤ (2 : ℝ)^d * (6 / (s : ℝ)) :=
    mul_le_mul_of_nonneg_right hK (by positivity)
  have h := twiddleArray_error hs hcap l k hk' (hmono.trans hbound)
  have hroot : root (l+1) = unitPhase (Real.pi/(2:ℝ)^l) := by
    unfold root
    congr 1
    rw [pow_succ]
    ring
  rw [hroot, show (twiddles s d).getD l #[] = twiddleArray s l from ofFn_getD _ _ hl,
    ← Array.getElem_eq_getD (h := hk') default]
  exact h.trans hmono

#print axioms evaluate_error

/-- Uniform enclosure of the mathematical transform of a supplied fixed vector. -/
theorem fixedVector_error {s d cap : ℕ} (hs : 0 < s) (hcap : s ≤ 2^60)
    (hsmall : 6*2^d ≤ s) (a : Array Fixed) (ha : a.size = 2^d)
    (hmax : within cap a = true) {j : ℕ} (hj : j < 2^d) :
    ‖radixDFT (2^d) (root d) (fun k => (a.getD k default).value s) j -
      ((evaluate s d a).getD j default).value s‖ ≤
      error s 0 (tableError s d) ((cap : ℝ)/s) d :=
  evaluate_error hs hcap hsmall a (fun k => (a.getD k default).value s)
    (fun _ _ => by simp) (fun _ h => norm_of_within hs hmax (by simpa [ha] using h)) hj

/-- Using the sum of the input radii avoids amplifying the error of sparse
moment vectors by the number of empty Fourier bins. -/
theorem evaluate_mass_error {s d cap : ℕ} (hs : 0 < s) (hcap : s ≤ 2^60)
    (hsmall : 6*2^d ≤ s) (a : Array Fixed) (ha : a.size = 2^d)
    (hmax : within cap a = true) (f : ℕ → ℂ) (radius : ℕ → ℝ)
    (hin : ∀ i < 2^d, ‖f i - (a.getD i default).value s‖ ≤ radius i)
    {j : ℕ} (hj : j < 2^d) :
    ‖radixDFT (2^d) (root d) f j - ((evaluate s d a).getD j default).value s‖ ≤
      (∑ i ∈ Finset.range (2^d), radius i) +
        error s 0 (tableError s d) ((cap : ℝ)/s) d := by
  classical
  let g i := (a.getD i default).value s
  let x := radixDFT (2^d) (root d) f j
  let y := radixDFT (2^d) (root d) g j
  let z := ((evaluate s d a).getD j default).value s
  have hxy : ‖x-y‖ ≤ ∑ i ∈ Finset.range (2^d), radius i := by
    unfold x y radixDFT
    rw [← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum (fun i hi => ?_)
    rw [← sub_mul, norm_mul, norm_pow, root_norm, one_pow, mul_one]
    exact hin i (Finset.mem_range.mp hi)
  have hyz : ‖y-z‖ ≤ error s 0 (tableError s d) ((cap : ℝ)/s) d :=
    fixedVector_error hs hcap hsmall a ha hmax hj
  have h := norm_add_le (x-y) (y-z)
  rw [show x-y+(y-z) = x-z by ring] at h
  exact h.trans (add_le_add hxy hyz)

theorem fixedVector_output {s d cap outCap : ℕ} (hs : 0 < s) (hcap : s ≤ 2^60)
    (hsmall : 6*2^d ≤ s) (a : Array Fixed) (ha : a.size = 2^d)
    (hmax : within cap a = true) (hout : within outCap (evaluate s d a) = true)
    {j : ℕ} (hj : j < 2^d) :
    ‖radixDFT (2^d) (root d) (fun k => (a.getD k default).value s) j‖ ≤
      (outCap : ℝ)/s + error s 0 (tableError s d) ((cap : ℝ)/s) d := by
  let f := radixDFT (2^d) (root d) (fun k => (a.getD k default).value s) j
  let o := ((evaluate s d a).getD j default).value s
  have hf : ‖f-o‖ ≤ error s 0 (tableError s d) ((cap : ℝ)/s) d :=
    fixedVector_error hs hcap hsmall a ha hmax hj
  have ho : ‖o‖ ≤ (outCap : ℝ)/s := norm_of_within hs hout (by simpa using hj)
  have h := norm_add_le (f-o) o
  rw [sub_add_cancel] at h
  linarith only [h, hf, ho]

#print axioms fixedVector_error
#print axioms evaluate_mass_error
#print axioms fixedVector_output

end MertensAdaptive
