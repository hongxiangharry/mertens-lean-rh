import FactorBatch

namespace MertensFullGrid

open MertensAdaptive MertensKernel.Phase

/-- A row needs only one seed and a scan of 512 entries. It never
materializes the full table of powers of the length-262144 root. -/
def crossRowAt (s d j : ℕ) : List Fixed :=
  let seed := fixedTwiddleIter s (fixedTwiddleSeed s (2*d-1)) j
  (List.replicate (2^d-1) ()).scanl (fun acc _ => seed.mul s acc) (fixedOne s)

private theorem foldl_step (s : ℕ) (seed : Fixed) (n : ℕ) :
    (List.replicate n ()).foldl (fun acc _ => seed.mul s acc) (fixedOne s) =
      fixedTwiddleIter s seed n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', List.foldl_append, ih]
    rfl

theorem crossRowAt_length (s d j : ℕ) : (crossRowAt s d j).length = 2^d := by
  simpa [crossRowAt, -List.reduceReplicate] using Nat.sub_add_cancel
    (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := d))

theorem crossRowAt_get {s d x j : ℕ} (hx : x < 2^d) :
    (crossRowAt s d j).getD x default =
      fixedTwiddleIter s (fixedTwiddleIter s (fixedTwiddleSeed s (2*d-1)) j) x := by
  have h := show x < (crossRowAt s d j).length by rwa [crossRowAt_length]
  rw [List.getD_eq_getElem _ _ h]
  have hn : min x (2^d-1) = x := by omega
  simp [crossRowAt, List.take_replicate, hn, foldl_step, -List.reduceReplicate]

theorem crossRowAt_error {s d x j : ℕ} (hs : 0 < s) (hcap : s ≤ 2^60) (hd : 0 < d)
    (hsmall : (2^d-1)*(12*(2^d-1)+2) ≤ s) (hx : x < 2^d) (hj : j < 2^d) :
    ‖root (2*d)^(x*j) - ((crossRowAt s d j).getD x default).value s‖ ≤
      (((2^d-1 : ℕ)*(12*(2^d-1)+2) : ℕ) : ℝ)/(s : ℝ) := by
  let m : ℕ := 2^d-1
  let seed := fixedTwiddleIter s (fixedTwiddleSeed s (2*d-1)) j
  have hpos : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsize : (m : ℝ)*(12*(m : ℝ)+2) ≤ (s : ℝ) := by exact_mod_cast hsmall
  have hjr : (j : ℝ) ≤ m := by exact_mod_cast (show j ≤ m by dsimp [m]; omega)
  have hxr : (x : ℝ) ≤ m := by exact_mod_cast (show x ≤ m by dsimp [m]; omega)
  have hm : 1 ≤ (m : ℝ) := by
    have hp : 2^1 ≤ 2^d := Nat.pow_le_pow_right (by decide) hd
    exact_mod_cast (show 1 ≤ m by dsimp [m]; omega)
  have hfirst : (j : ℝ)*(6/(s : ℝ)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hpos]
    have hmul : (m : ℝ)*6 ≤ (m : ℝ)*(12*(m : ℝ)+2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hm]) (by positivity)
    linarith only [hjr, hmul, hsize]
  have hjs : j < (twiddleArray s (2*d-1)).size := by
    rw [twiddleArray_size]
    exact hj.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hseed := twiddleArray_error hs hcap (2*d-1) j hjs hfirst
  rw [twiddleArray_get] at hseed
  have hroot : root (2*d) = unitPhase (Real.pi/(2 : ℝ)^(2*d-1)) := by
    unfold root
    congr 1
    have hpow : (2 : ℝ)^(2*d) = (2 : ℝ)^(2*d-1)*2 := by
      calc
        _ = (2 : ℝ)^((2*d-1)+1) := congrArg (fun n : ℕ => (2 : ℝ)^n) (by omega)
        _ = _ := pow_succ _ _
    rw [hpow]
    ring
  rw [← hroot] at hseed
  change ‖root (2*d)^j-seed.value s‖ ≤ (j : ℝ)*(6/(s : ℝ)) at hseed
  let δ : ℝ := 2*((j : ℝ)*(6/(s : ℝ))) + 2/(s : ℝ)
  have hδ : (x : ℝ)*δ ≤ ((m : ℝ)*(12*(m : ℝ)+2))/(s : ℝ) := by
    dsimp [δ]
    apply (le_div_iff₀ hpos).2
    have hxj : (x : ℝ) * (12*(j : ℝ)+2) ≤ (m : ℝ)*(12*(m : ℝ)+2) := by gcongr
    calc
      _ = (x : ℝ)*(12*(j : ℝ)+2) := by field_simp; ring
      _ ≤ _ := hxj
  have hinit : (fixedOne s).value s = 1 := by
    apply Complex.ext <;> simp [Fixed.value, fixedOne, hpos.ne']
  have hstep (i : ℕ) :
      ‖seed.value s*(fixedTwiddleIter s seed i).value s-
        (fixedTwiddleIter s seed (i+1)).value s‖ ≤ 2/(s : ℝ) :=
    Fixed.value_mul_error hs seed _
  have hun := unitPowers_error (fun i => (fixedTwiddleIter s seed i).value s)
    (by simp : ‖root (2*d)^j‖ = 1) hseed (by positivity) hinit hstep x
    (hδ.trans ((div_le_one hpos).2 hsize))
  rw [crossRowAt_get hx, Nat.mul_comm x j, pow_mul]
  push_cast
  exact hun.trans hδ

def crossRow (s j : ℕ) : List Fixed := crossRowAt s 9 j

theorem crossRow_error {s x j : ℕ} (hs : 0 < s) (hcap : s ≤ 2^60)
    (hsmall : 3147000 ≤ s) (hx : x < 512) (hj : j < 512) :
    ‖root 18^(x*j) - ((crossRow s j).getD x default).value s‖ ≤
      3147000/(s : ℝ) := by
  have h := crossRowAt_error (d := 9) hs hcap (by decide) (by
    exact (show (2^9-1)*(12*(2^9-1)+2) ≤ 3147000 by decide).trans hsmall) hx hj
  refine h.trans ?_
  gcongr
  norm_num

#print axioms crossRowAt_get
#print axioms crossRowAt_error
#print axioms crossRow_error

end MertensFullGrid
