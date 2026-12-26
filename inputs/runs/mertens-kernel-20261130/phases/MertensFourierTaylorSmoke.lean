import MertensFourierTaylor

namespace MertensKernel.Phase.Smoke

private def a : ComplexRat := ⟨1, 1⟩
private def b : ComplexRat := ⟨2, -1⟩
private def w : ComplexRat := ⟨0, 1⟩
private def plus : ComplexRat := ⟨2, 3⟩
private def minus : ComplexRat := ⟨0, -1⟩

private theorem exactGuards : ButterflyCheck a b w plus minus 3 0 := by decide +kernel

theorem exactButterfly :
    ‖(a.toComplex+w.toComplex*b.toComplex)-plus.toComplex‖ ≤ 0 ∧
    ‖(a.toComplex-w.toComplex*b.toComplex)-minus.toComplex‖ ≤ 0 := by
  have hw : w.toComplex = Complex.I := by
    apply Complex.ext <;> norm_num [w, ComplexRat.toComplex]
  have hunit : ‖w.toComplex‖ = 1 := by simp [hw]
  have hExact (z : ComplexRat) : ‖z.toComplex-z.toComplex‖ ≤ 0 := by simp
  simpa using checkedButterfly a b w plus minus exactGuards
    hunit (hExact a) (hExact b) (hExact w)

theorem rejectsBadOutput : ¬ ButterflyCheck a b w ⟨2, 4⟩ minus 3 0 := by decide +kernel

#print axioms exactButterfly
#print axioms rejectsBadOutput

end MertensKernel.Phase.Smoke
