import CoeffBucket
import CoeffFiniteSum

namespace MertensFullGrid.Coeff

open MertensAdaptive
open scoped BigOperators

abbrev Records := List Fast.CoeffRecord
def words (records : Records) : List ℕ := records.flatMap Prod.fst
def rowsAt (records : Records) (k : ℕ) : List ℕ := (records.getD k ([], [])).1
noncomputable def centerAt (records : Records) (p k : ℕ) : ℂ :=
  value ((records.getD k ([], [])).2.getD p (0,0))

def tagsOk (records : Records) : Prop :=
  (records.zipIdx.all (fun (row, k) => bucketGuard k row.1)) = true

def momentsOk (records : Records) : Prop :=
  records.all (fun row => decide (row.2.length = 7) &&
    row.2.zipIdx.all (fun (c, p) => momentGuard row.1 p c)) = true

private theorem getD_record {records : Records} {k : ℕ} (hk : k < records.length) :
    records.getD k ([], []) = records[k] := by
  rw [List.getD_eq_getElem?_getD, getElem?_pos records k hk, Option.getD_some]

private theorem all_rows_guard {records : Records} (h : tagsOk records)
    {w : ℕ} (hw : w ∈ words records) : rowGuard w = true := by
  obtain ⟨r, hr, hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (record_guard h hk) w hw)).2

theorem word_residual {records : Records} (h : tagsOk records) (i : Fin (words records).length) :
    |gamma (words records)[i] - (bin (words records)[i] : ℝ)*Real.pi| ≤ 1.571 :=
  residual_bound (all_rows_guard h (List.getElem_mem i.isLt))

noncomputable def analyticBucket (records : Records) (p k : ℕ) : ℂ :=
  MertensAdaptive.bucketMoment 18 (fun i : Fin (words records).length => bin (words records)[i])
    (shiftedMoment (fun i => gamma (words records)[i])
      (fun i => 2/gamma (words records)[i]) gridOrigin (1/2)
      (fun i => bin (words records)[i]) p) k

theorem analyticBucket_eq {records : Records} (h : tagsOk records) (p k : ℕ) :
    analyticBucket records p k = ((rowsAt records k).map fun w => exactMoment w p).sum := by
  unfold analyticBucket MertensAdaptive.bucketMoment
  have hbin (i : Fin (words records).length) :
      bin (words records)[i] % 2^18 = bin (words records)[i] := by
    apply Nat.mod_eq_of_lt
    have hh := all_rows_guard h (List.getElem_mem i.isLt)
    have hr : denominator ≤ gammaCode (words records)[i] ∧
        gammaCode (words records)[i] ≤ 52000*denominator ∧ bin (words records)[i] < 16400 ∧
        turns (words records)[i] < 2000000 ∧ (phaseNum (words records)[i]).natAbs ≤ scale ∧
        (residualNum (words records)[i]).natAbs ≤ 1570797*scale/1000000 := of_decide_eq_true hh
    exact hr.2.2.1.trans (by decide)
  simp only [hbin]
  change (∑ i ∈ Finset.univ.filter (fun i : Fin (words records).length =>
    bin (words records)[i] = k), exactMoment (words records)[i] p) = _
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i : Fin (words records).length =>
            decide (bin (words records)[i] = k) = true), exactMoment (words records)[i] p := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp
    _ = (((words records).filter (fun w => decide (bin w = k))).map
            fun w => exactMoment w p).sum :=
      sum_filter_index (words records) (fun w => decide (bin w = k)) (fun w => exactMoment w p)
    _ = _ := by rw [show (words records).filter (fun w => decide (bin w = k)) =
        rowsAt records k from filter_records h k]

private theorem rows_count {records : Records} (hlen : records.length = 16400)
    (hwords : (words records).length = 65536) :
    (∑ k ∈ Finset.range 16400, ((rowsAt records k).length : ℝ)) = 65536 := by
  have hh : (∑ k ∈ Finset.range records.length, (rowsAt records k).length) = (words records).length := by
    rw [← Fin.sum_univ_eq_sum_range, ← List.sum_ofFn]
    have he (i : Fin records.length) : (rowsAt records i).length = records[i.val].1.length := by
      simp only [rowsAt, getD_record i.isLt]
    simp only [he]
    rw [List.ofFn_getElem_eq_map records (fun r => r.1.length), words, List.length_flatMap]
  have he := congrArg (fun n : ℕ => (n : ℝ)) hh
  simpa only [Nat.cast_sum, hlen, hwords, Nat.cast_ofNat] using he

/-- The sum of ingress radii covers every input bin in the full transform. -/
theorem analyticIngress {records : Records}
    (hlen : records.length = 16400) (hwords : (words records).length = 65536)
    (h : tagsOk records) (hm : momentsOk records) {p : ℕ} (hp : p < 7) :
    (∑ k ∈ Finset.range 262144,
      ‖analyticBucket records p k - centerAt records p k‖) ≤ 0.0361 := by
  refine total_bucket_error (rowsAt records) _ _ (rows_count hlen hwords).le ?_ ?_
  · intro k hk
    have hk' : k < records.length := by rw [hlen]; exact hk
    have htag := record_guard h hk'
    have hmoment := List.all_eq_true.mp hm _ (List.getElem_mem hk')
    obtain ⟨hc, ha⟩ := Bool.and_eq_true_iff.mp hmoment
    have hs : p < records[k].2.length := by rw [of_decide_eq_true hc]; exact hp
    have hz : p < records[k].2.zipIdx.length := by simpa using hs
    have hg := List.all_eq_true.mp ha _ (List.getElem_mem hz)
    rw [List.getElem_zipIdx] at hg
    have hrow (w : ℕ) (hw : w ∈ records[k].1) : rowGuard w = true :=
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp htag w hw)).2
    rw [analyticBucket_eq h, rowsAt, centerAt, getD_record hk',
      List.getD_eq_getElem?_getD, getElem?_pos records[k].2 p hs, Option.getD_some]
    exact bucket_error hp hrow (by simpa using hg)
  · intro k hk
    have hn : ¬ k < records.length := by omega
    have he : records.getD k ([], []) = ([], []) := by
      rw [List.getD_eq_getElem?_getD, getElem?_neg records k hn, Option.getD_none]
    rw [analyticBucket_eq h]
    simp only [rowsAt, centerAt, he, List.map_nil, List.sum_nil, List.getD_nil]
    apply Complex.ext <;> simp [value, Fixed.value]

#print axioms word_residual
#print axioms analyticBucket_eq
#print axioms analyticIngress

end MertensFullGrid.Coeff
