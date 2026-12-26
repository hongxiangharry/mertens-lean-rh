module
public import ZeroBandOrdinates128
public import AdaptiveZeros000129

@[expose] public section

namespace MertensZeroReplay.Zero256

def rows : List Bracket := ZeroBandOrdinates128.rows ++ AdaptiveZeros000129.rows

theorem certified : Certificate rows :=
  Certificate.append_of_endpoints ZeroBandOrdinates128.certified AdaptiveZeros000129.certified
    (a := ⟨28321118573, 28321118574⟩) (b := ⟨28483596398, 28483596399⟩)
    rfl rfl (by decide)

#print axioms certified

end MertensZeroReplay.Zero256
