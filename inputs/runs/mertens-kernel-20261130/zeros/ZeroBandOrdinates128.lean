module
public import ZeroBandOrdinates
public import ZeroBandOrdinatesMore

@[expose] public section

namespace MertensZeroReplay.ZeroBandOrdinates128

def rows : List Bracket := ZeroBandOrdinates.rows ++ ZeroBandOrdinatesMore.rows

theorem certified : Certificate rows :=
  Certificate.append_of_endpoints ZeroBandOrdinates.certified ZeroBandOrdinatesMore.certified
    (a := ⟨16991197647, 16991197648⟩) (b := ⟨17341153651, 17341153652⟩)
    rfl rfl (by decide)

#print axioms certified

end MertensZeroReplay.ZeroBandOrdinates128
