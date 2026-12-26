module

public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.BigOperators.Fin
public import FastFFTLink
public import CoeffBasics

@[expose] public section

namespace MertensFullGrid.Coeff
open scoped BigOperators

private theorem sum_map_filter {α A : Type*} [AddCommMonoid A]
    (l : List α) (test : α → Bool) (f : α → A) :
    ((l.filter test).map f).sum = (l.map fun w => if test w then f w else 0).sum := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    cases h : test w <;> simp [h, ih]

/-- Sum the shifted coefficients over a fiber of the radix-bin map. The
certificate list indexes each occurrence even when a bucket has several roots. -/
theorem sum_filter_index {α A : Type*} [AddCommMonoid A]
    (l : List α) (test : α → Bool) (f : α → A) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin l.length => test l[i] = true), f l[i]) =
      ((l.filter test).map f).sum := by
  let g (w : α) := if test w then f w else 0
  rw [Finset.sum_filter, ← List.sum_ofFn]
  change (List.ofFn (fun i : Fin l.length => g l[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map l g, sum_map_filter]

theorem record_guard {records : List Fast.CoeffRecord}
    (h : (records.zipIdx.all (fun (row, k) => bucketGuard k row.1)) = true)
    {k : Nat} (hk : k < records.length) :
    bucketGuard k records[k].1 = true := by
  have hzip : k < records.zipIdx.length := by simpa using hk
  have hv := List.all_eq_true.mp h _ (List.getElem_mem hzip)
  rw [List.getElem_zipIdx] at hv
  simpa using hv

/-- The checked bin tags determine the chart used by the analytic finite sum. -/
theorem filter_records {records : List Fast.CoeffRecord}
    (h : (records.zipIdx.all (fun (row, k) => bucketGuard k row.1)) = true) (k : Nat) :
    (records.flatMap Prod.fst).filter (fun w => decide (bin w = k)) =
      (records.getD k ([],[])).1 := by
  have ht : ∀ i (hi : i < (records.map Prod.fst).length) w,
      w ∈ (records.map Prod.fst)[i] → bin w = 0+i := by
    intro i hi w hw
    rw [List.getElem_map] at hw
    have hi' : i < records.length := by simpa using hi
    have hv := List.all_eq_true.mp (record_guard h hi') w hw
    rw [Nat.zero_add]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1
  have hm := Fast.filterBuckets bin (records.map Prod.fst) 0 k (Nat.zero_le _) ht
  rw [Nat.sub_zero] at hm
  rw [List.flatMap, hm]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases records[k]? <;> rfl

#print axioms sum_filter_index
#print axioms record_guard
#print axioms filter_records

end MertensFullGrid.Coeff
