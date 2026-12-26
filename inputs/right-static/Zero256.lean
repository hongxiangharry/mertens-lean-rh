module
public import LeftZeroChunk00
@[expose] public section

namespace MertensZeroReplay.Zero256

def rows : List Bracket := LeftZeroChunk00.rows.take 256

theorem certified : Certificate rows :=
  ⟨fun r hr => LeftZeroChunk00.certified.contains r (List.mem_of_mem_take hr),
   by decide +kernel⟩

#print axioms certified

end MertensZeroReplay.Zero256
