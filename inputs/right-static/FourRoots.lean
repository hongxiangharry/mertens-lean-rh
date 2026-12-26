module
public import Zero256
public import Conjectures.Goldbach.RHFourWheelMertensLower
@[expose] public section

namespace MertensAdaptive.FourRootsCert

open MertensZeroReplay
set_option maxRecDepth 200000

theorem fourRoots : FiniteScoreNumerical.FourRoots := by
  have hlen : Zero256.rows.length = 256 := by decide +kernel
  have h0lo : (Zero256.rows[0]'(by decide +kernel)).lo = 1413472514 := by decide +kernel
  have h0hi : (Zero256.rows[0]'(by decide +kernel)).hi = 1413472515 := by decide +kernel
  have h1lo : (Zero256.rows[1]'(by decide +kernel)).lo = 2102203963 := by decide +kernel
  have h1hi : (Zero256.rows[1]'(by decide +kernel)).hi = 2102203964 := by decide +kernel
  have h2lo : (Zero256.rows[2]'(by decide +kernel)).lo = 2501085758 := by decide +kernel
  have h2hi : (Zero256.rows[2]'(by decide +kernel)).hi = 2501085759 := by decide +kernel
  have h3lo : (Zero256.rows[3]'(by decide +kernel)).lo = 3042487612 := by decide +kernel
  have h3hi : (Zero256.rows[3]'(by decide +kernel)).hi = 3042487613 := by decide +kernel
  refine ⟨fun i => Zero256.certified.ordinate ⟨i.val, by omega⟩, ?_, ?_⟩
  · intro i
    have hmem := Zero256.certified.ordinate_mem ⟨i.val, by omega⟩
    rw [Bracket.lower_eq, Bracket.upper_eq] at hmem
    fin_cases i
    · change 14.13472514 ≤ _ ∧ _ ≤ 14.13472515
      dsimp only [Fin.getElem_fin] at hmem ⊢
      rw [h0lo, h0hi] at hmem; norm_num at hmem ⊢; exact ⟨hmem.1.le, hmem.2.le⟩
    · change 21.02203963 ≤ _ ∧ _ ≤ 21.02203964
      dsimp only [Fin.getElem_fin] at hmem ⊢
      rw [h1lo, h1hi] at hmem; norm_num at hmem ⊢; exact ⟨hmem.1.le, hmem.2.le⟩
    · change 25.01085758 ≤ _ ∧ _ ≤ 25.01085759
      dsimp only [Fin.getElem_fin] at hmem ⊢
      rw [h2lo, h2hi] at hmem; norm_num at hmem ⊢; exact ⟨hmem.1.le, hmem.2.le⟩
    · change 30.42487612 ≤ _ ∧ _ ≤ 30.42487613
      dsimp only [Fin.getElem_fin] at hmem ⊢
      rw [h3lo, h3hi] at hmem; norm_num at hmem ⊢; exact ⟨hmem.1.le, hmem.2.le⟩
  · intro i
    have hz := Zero256.certified.zeta_zero ⟨i.val, by omega⟩
    simpa [MertensFiniteZeroScore.critical, mul_comm Complex.I] using hz

#print axioms fourRoots

end MertensAdaptive.FourRootsCert
