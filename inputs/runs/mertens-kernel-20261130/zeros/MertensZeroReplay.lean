module

public import Zeta.Zeros.BuildCerts
public meta import Zeta.Zeros.BuildCerts

@[expose] public section

namespace MertensZeroReplay

structure Bracket where
  lo : ℕ
  hi : ℕ

noncomputable def Bracket.lower (r : Bracket) : ℝ := Enclosure.sfrac false r.lo 100000000
noncomputable def Bracket.upper (r : Bracket) : ℝ := Enclosure.sfrac false r.hi 100000000

theorem Bracket.lower_eq (r : Bracket) : r.lower = (r.lo : ℝ) / 100000000 :=
  Enclosure.sfrac_false_div _ _

theorem Bracket.upper_eq (r : Bracket) : r.upper = (r.hi : ℝ) / 100000000 :=
  Enclosure.sfrac_false_div _ _

def Bracket.HasZero (r : Bracket) : Prop :=
  ∃ γ ∈ Set.Ioo r.lower r.upper, riemannZeta (1 / 2 + Complex.I * γ) = 0

/-- Each listed open interval contains a critical-line zero. Consecutive intervals
may touch at their endpoints. This certificate makes no completeness claim. -/
structure Certificate (rows : List Bracket) : Prop where
  contains : ∀ r ∈ rows, r.HasZero
  chain : rows.IsChain (fun r s => r.hi ≤ s.lo)

namespace Certificate

/-- Shards can be combined by verifying only the seam. -/
theorem append {l r : List Bracket} (hl : Certificate l) (hr : Certificate r)
    (seam : ∀ a ∈ l.getLast?, ∀ b ∈ r.head?, a.hi ≤ b.lo) :
    Certificate (l ++ r) := by
  refine ⟨?_, hl.chain.append hr.chain seam⟩
  intro a h
  exact (List.mem_append.mp h).elim (hl.contains a) (hr.contains a)

theorem append_of_endpoints {l r : List Bracket} {a b : Bracket}
    (hl : Certificate l) (hr : Certificate r)
    (ha : l.getLast? = some a) (hb : r.head? = some b) (hle : a.hi ≤ b.lo) :
    Certificate (l ++ r) := by
  apply hl.append hr
  simp [ha, hb, hle]

variable {rows : List Bracket} (C : Certificate rows)
include C

theorem witness (i : Fin rows.length) : rows[i].HasZero :=
  C.contains _ (List.getElem_mem i.isLt)

noncomputable def ordinate (i : Fin rows.length) : ℝ := (C.witness i).choose

theorem ordinate_mem (i : Fin rows.length) : C.ordinate i ∈
    Set.Ioo rows[i].lower rows[i].upper :=
  (C.witness i).choose_spec.1

theorem zeta_zero (i : Fin rows.length) :
    riemannZeta (1 / 2 + Complex.I * C.ordinate i) = 0 :=
  (C.witness i).choose_spec.2

theorem ordinate_pos (i : Fin rows.length) : 0 < C.ordinate i := by
  apply lt_of_le_of_lt _ (C.ordinate_mem i).1
  simp only [Bracket.lower, Enclosure.sfrac_false_div]
  positivity

theorem disjoint : rows.Pairwise (fun r s => r.hi ≤ s.lo) := by
  suffices aux : ∀ ys : List Bracket,
      (∀ r ∈ ys, r.HasZero) → ys.IsChain (fun r s => r.hi ≤ s.lo) →
      ys.Pairwise (fun r s => r.hi ≤ s.lo) from aux rows C.contains C.chain
  intro ys
  induction ys with
  | nil => simp
  | cons r ys ih =>
    intro hz hc
    cases ys with
    | nil => simp
    | cons s zs =>
      obtain ⟨hrs, hs⟩ := List.isChain_cons_cons.mp hc
      have p := ih (List.forall_mem_cons.mp hz).2 hs
      apply List.pairwise_cons.mpr ⟨?_, p⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hrs
      obtain ⟨γ, hγ, _⟩ := hz s (by simp)
      have hso : s.lo ≤ s.hi := by
        have h := hγ.1.trans hγ.2
        simp only [Bracket.lower, Bracket.upper, Enclosure.sfrac_false_div] at h
        exact_mod_cast ((div_lt_div_iff_of_pos_right (by norm_num)).1 h).le
      exact hrs.trans (hso.trans ((List.pairwise_cons.mp p).1 u hu))

theorem strictMono : StrictMono C.ordinate := by
  intro i j hij
  have h := (List.pairwise_iff_getElem.mp C.disjoint) i.val j.val i.isLt j.isLt hij
  have hh : rows[i].upper ≤ rows[j].lower := by
    simp only [Bracket.lower, Bracket.upper, Enclosure.sfrac_false_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
  exact (C.ordinate_mem i).2.trans (hh.trans_lt (C.ordinate_mem j).1)

end Certificate

open Lean Elab Tactic Meta Zeta.Certificates

/-- Build an Euler–Maclaurin endpoint-sign proof. The final expression is checked
by the Lean kernel even if the decimal inputs or approximation parameters are wrong. -/
elab "certify_em " lo:num hi:num cutoff:num order:num : tactic => do
  let r : Row := ⟨lo.getNat, 8, hi.getNat, 8, cutoff.getNat, cutoff.getNat,
    order.getNat, order.getNat⟩
  let proof ← liftMetaM do
    let interval ← buildInterval r
    let cert ← buildCertifiedEM r (rowPrecision r.lm r.ldp r.rm r.rdp) (← retriesEM)
    pure <| mkApp2 (mkConst ``riemannZeta.exists_zero_of_zIntervalEM_certificate) interval cert
  liftMetaFinishingTactic (·.assign proof)

end MertensZeroReplay
