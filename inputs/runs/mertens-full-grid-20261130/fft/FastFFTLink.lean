module

public import FastFFT

@[expose] public section

namespace MertensFullGrid.Fast

abbrev CoeffRecord := List Nat × List C

/-- Read a coefficient by its chunk and its position within that chunk. -/
def coeffAt (chunks : List (List CoeffRecord)) (p k : Nat) : C :=
  (((chunks.getD (k/128) []).getD (k%128) ([],[])).2.getD p (0,0))

private theorem flatten_lookup {α : Type} (fallback : α) {n last : Nat}
    (hlast : last ≤ 128) (chunks : List (List α))
    (hshape : chunks.map List.length = List.replicate n 128 ++ [last]) (k : Nat) :
    chunks.flatten.getD k fallback =
      (chunks.getD (k/128) []).getD (k%128) fallback := by
  induction n generalizing chunks k with
  | zero =>
    cases chunks with
    | nil => simp at hshape
    | cons xs cs =>
      cases cs with
      | nil =>
        have hx : xs.length = last := by simpa using hshape
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        by_cases hk : k < 128
        · rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, List.getD_cons_zero]
        · have hkn : xs[k]? = none := getElem?_neg _ _ (by omega)
          have hd : ¬ k/128 < [xs].length := by
            simp only [List.length_cons, List.length_nil]
            omega
          have ho : ([xs] : List (List α))[k/128]? = none :=
            getElem?_neg _ _ hd
          rw [List.getD_eq_getElem?_getD, hkn, Option.getD_none,
            List.getD_eq_getElem?_getD (l := [xs]), ho]
          rfl
      | cons _ _ => simp at hshape
  | succ n ih =>
    cases chunks with
    | nil => simp at hshape
    | cons xs cs =>
      have hh : xs.length = 128 ∧ cs.map List.length = List.replicate n 128 ++ [last] := by
        simpa only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] using hshape
      rw [List.flatten_cons]
      by_cases hk : k < 128
      · rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk, List.getD_cons_zero,
          List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [hh.1] using hk)]
        rfl
      · have hge : xs.length ≤ k := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hh.1,
          ← List.getD_eq_getElem?_getD, ih cs hh.2]
        have hd : k / 128 = (k-128) / 128 + 1 := by omega
        have hm : k % 128 = (k-128) % 128 := by omega
        rw [hd, hm, List.getD_cons_succ]

theorem coeffAt_eq {chunks : List (List CoeffRecord)} {n last : Nat}
    (hlast : last ≤ 128)
    (hshape : chunks.map List.length = List.replicate n 128 ++ [last]) (p k : Nat) :
    coeffAt chunks p k = ((chunks.flatten.getD k ([],[])).2.getD p (0,0)) := by
  unfold coeffAt
  rw [flatten_lookup ([],[]) hlast chunks hshape k]

/-- Only 33 of the y-indices can belong to active Fourier bins. -/
def coefficientColumn (chunks : List (List CoeffRecord)) (p x : Nat) : List C :=
  (List.range 33).map (fun y => coeffAt chunks p (x+512*y)) ++ List.replicate 479 (0,0)

def columnAgrees (chunks : List (List CoeffRecord)) (p x : Nat) (c : ColumnData) : Bool :=
  equalList (decode c.input) (coefficientColumn chunks p x)

theorem columnAgrees_sound {chunks : List (List CoeffRecord)} {n last : Nat}
    (hlast : last ≤ 128)
    (hshape : chunks.map List.length = List.replicate n 128 ++ [last])
    (hlen : chunks.flatten.length ≤ 16896)
    {p x : Nat} {c : ColumnData} (h : columnAgrees chunks p x c = true) (y : Nat) :
    (decode c.input).getD y (0,0) =
      ((chunks.flatten.getD (x+512*y) ([],[])).2.getD p (0,0)) := by
  unfold columnAgrees at h
  rw [eq_of_equalList h]
  unfold coefficientColumn
  by_cases hy : y < 33
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hy),
      List.getElem?_map, List.getElem?_range hy, Option.map_some, Option.getD_some,
      coeffAt_eq hlast hshape]
  · have hk : ¬ x+512*y < chunks.flatten.length := by omega
    have ho : chunks.flatten[x+512*y]? = none := getElem?_neg _ _ hk
    have hny : ((List.range 33).map (fun y => coeffAt chunks p (x+512*y))).length ≤ y := by
      simpa using Nat.le_of_not_gt hy
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hny, List.getElem?_replicate,
      List.getD_eq_getElem?_getD (l := chunks.flatten), ho, Option.getD_none]
    split <;> rfl

/-- Check a consecutive group of columns against the very same coefficient
records that carry the midpoint and coefficient magnitude checks. -/
def columnsAgree (chunks : List (List CoeffRecord)) (p start : Nat)
    (columns : List ColumnData) : Bool :=
  (columns.zipIdx start).all (fun (c, x) => columnAgrees chunks p x c)

@[simp] theorem columnsAgree_nil (chunks : List (List CoeffRecord)) (p start : Nat) :
    columnsAgree chunks p start [] = true := rfl

theorem columnsAgree_append (chunks : List (List CoeffRecord)) (p start : Nat)
    (first rest : List ColumnData) :
    columnsAgree chunks p start (first ++ rest) =
      (columnsAgree chunks p start first &&
        columnsAgree chunks p (start + first.length) rest) := by
  simp only [columnsAgree, List.zipIdx_append, List.all_append]

theorem columnsAgree_getD {chunks : List (List CoeffRecord)} {p start x : Nat}
    {columns : List ColumnData} (h : columnsAgree chunks p start columns = true)
    (hx : x < columns.length) :
    columnAgrees chunks p (start + x) (columns.getD x default) = true := by
  have hz : x < (columns.zipIdx start).length := by simpa using hx
  have hm := List.all_eq_true.mp h _ (List.getElem_mem hz)
  rw [List.getElem_zipIdx] at hm
  rw [List.getD_eq_getElem?_getD, getElem?_pos columns x hx, Option.getD_some]
  exact hm

/-- Once every stored entry carries its bucket index, filtering the flattened
list by that index recovers exactly the stored bucket, including empty ones. -/
theorem filterBuckets {α : Type} (tag : α → Nat) (buckets : List (List α))
    (start k : Nat) (hk : start ≤ k)
    (h : ∀ i (hi : i < buckets.length) w, w ∈ buckets[i] → tag w = start+i) :
    buckets.flatten.filter (fun w => decide (tag w = k)) =
      buckets.getD (k-start) [] := by
  induction buckets generalizing start with
  | nil => rfl
  | cons bucket rest ih =>
    have hb : ∀ w ∈ bucket, tag w = start := by
      intro w hw
      simpa using h 0 (by simp) w hw
    have hr : ∀ i (hi : i < rest.length) w, w ∈ rest[i] → tag w = (start+1)+i := by
      intro i hi w hw
      have hp := h (i+1) (by simpa using hi) w hw
      rwa [show start+(i+1) = (start+1)+i by omega] at hp
    simp only [List.flatten_cons, List.filter_append]
    by_cases he : k = start
    · subst k
      have hf : bucket.filter (fun w => decide (tag w = start)) = bucket :=
        List.filter_eq_self.mpr fun w hw => decide_eq_true (hb w hw)
      have ht : rest.flatten.filter (fun w => decide (tag w = start)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw htag
        obtain ⟨bs, hbs, hmem⟩ := List.mem_flatten.mp hw
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hbs
        have hv := hr i hi w hmem
        have hv' := of_decide_eq_true htag
        omega
      simp only [hf, ht, List.append_nil, Nat.sub_self, List.getD_cons_zero]
    · have hf : bucket.filter (fun w => decide (tag w = k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw htag
        exact he ((of_decide_eq_true htag).symm.trans (hb w hw))
      rw [hf, List.nil_append, ih (start+1) (by omega) hr,
        show k-start = (k-(start+1))+1 by omega, List.getD_cons_succ]

#print axioms coeffAt_eq
#print axioms columnAgrees_sound
#print axioms columnsAgree_append
#print axioms columnsAgree_getD
#print axioms filterBuckets

end MertensFullGrid.Fast
