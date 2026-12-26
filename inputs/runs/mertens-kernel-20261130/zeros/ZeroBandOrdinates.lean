module
public import MertensZeroReplay

@[expose] public section

namespace MertensZeroReplay
namespace ZeroBandOrdinates

def rows : List Bracket := [
  ⟨1413472514, 1413472515⟩,
  ⟨2102203963, 2102203964⟩,
  ⟨2501085758, 2501085759⟩,
  ⟨3042487612, 3042487613⟩,
  ⟨3293506158, 3293506159⟩,
  ⟨3758617815, 3758617816⟩,
  ⟨4091871901, 4091871902⟩,
  ⟨4332707328, 4332707329⟩,
  ⟨4800515088, 4800515089⟩,
  ⟨4977383247, 4977383248⟩,
  ⟨5297032147, 5297032148⟩,
  ⟨5644624769, 5644624770⟩,
  ⟨5934704400, 5934704401⟩,
  ⟨6083177852, 6083177853⟩,
  ⟨6511254404, 6511254405⟩,
  ⟨6707981052, 6707981053⟩,
  ⟨6954640171, 6954640172⟩,
  ⟨7206715767, 7206715768⟩,
  ⟨7570469069, 7570469070⟩,
  ⟨7714484006, 7714484007⟩,
  ⟨7933737502, 7933737503⟩,
  ⟨8291038085, 8291038086⟩,
  ⟨8473549298, 8473549299⟩,
  ⟨8742527461, 8742527462⟩,
  ⟨8880911120, 8880911121⟩,
  ⟨9249189927, 9249189928⟩,
  ⟨9465134404, 9465134405⟩,
  ⟨9587063422, 9587063423⟩,
  ⟨9883119421, 9883119422⟩,
  ⟨10131785100, 10131785101⟩,
  ⟨10372553804, 10372553805⟩,
  ⟨10544662305, 10544662306⟩,
  ⟨10716861118, 10716861119⟩,
  ⟨11102953554, 11102953555⟩,
  ⟨11187465917, 11187465918⟩,
  ⟨11432022091, 11432022092⟩,
  ⟨11622668032, 11622668033⟩,
  ⟨11879078286, 11879078287⟩,
  ⟨12137012500, 12137012501⟩,
  ⟨12294682929, 12294682930⟩,
  ⟨12425681855, 12425681856⟩,
  ⟨12751668387, 12751668388⟩,
  ⟨12957870419, 12957870420⟩,
  ⟨13108768853, 13108768854⟩,
  ⟨13349773720, 13349773721⟩,
  ⟨13475650975, 13475650976⟩,
  ⟨13811604205, 13811604206⟩,
  ⟨13973620895, 13973620896⟩,
  ⟨14112370740, 14112370741⟩,
  ⟨14311184580, 14311184581⟩,
  ⟨14600098248, 14600098249⟩,
  ⟨14742276534, 14742276535⟩,
  ⟨15005352042, 15005352043⟩,
  ⟨15092525761, 15092525762⟩,
  ⟨15302469381, 15302469382⟩,
  ⟨15611290929, 15611290930⟩,
  ⟨15759759181, 15759759182⟩,
  ⟨15884998817, 15884998818⟩,
  ⟨16118896413, 16118896414⟩,
  ⟨16303070968, 16303070969⟩,
  ⟨16553706918, 16553706919⟩,
  ⟨16718443997, 16718443998⟩,
  ⟨16909451541, 16909451542⟩,
  ⟨16991197647, 16991197648⟩
]

set_option maxHeartbeats 10000000 in
private theorem root_0 : (Bracket.mk 1413472514 1413472515).HasZero := by
  certify_em 1413472514 1413472515 30 16

set_option maxHeartbeats 10000000 in
private theorem root_1 : (Bracket.mk 2102203963 2102203964).HasZero := by
  certify_em 2102203963 2102203964 32 16

set_option maxHeartbeats 10000000 in
private theorem root_2 : (Bracket.mk 2501085758 2501085759).HasZero := by
  certify_em 2501085758 2501085759 33 16

set_option maxHeartbeats 10000000 in
private theorem root_3 : (Bracket.mk 3042487612 3042487613).HasZero := by
  certify_em 3042487612 3042487613 34 16

set_option maxHeartbeats 10000000 in
private theorem root_4 : (Bracket.mk 3293506158 3293506159).HasZero := by
  certify_em 3293506158 3293506159 35 16

set_option maxHeartbeats 10000000 in
private theorem root_5 : (Bracket.mk 3758617815 3758617816).HasZero := by
  certify_em 3758617815 3758617816 36 16

set_option maxHeartbeats 10000000 in
private theorem root_6 : (Bracket.mk 4091871901 4091871902).HasZero := by
  certify_em 4091871901 4091871902 37 16

set_option maxHeartbeats 10000000 in
private theorem root_7 : (Bracket.mk 4332707328 4332707329).HasZero := by
  certify_em 4332707328 4332707329 37 16

set_option maxHeartbeats 10000000 in
private theorem root_8 : (Bracket.mk 4800515088 4800515089).HasZero := by
  certify_em 4800515088 4800515089 39 16

set_option maxHeartbeats 10000000 in
private theorem root_9 : (Bracket.mk 4977383247 4977383248).HasZero := by
  certify_em 4977383247 4977383248 39 16

set_option maxHeartbeats 10000000 in
private theorem root_10 : (Bracket.mk 5297032147 5297032148).HasZero := by
  certify_em 5297032147 5297032148 40 16

set_option maxHeartbeats 10000000 in
private theorem root_11 : (Bracket.mk 5644624769 5644624770).HasZero := by
  certify_em 5644624769 5644624770 41 16

set_option maxHeartbeats 10000000 in
private theorem root_12 : (Bracket.mk 5934704400 5934704401).HasZero := by
  certify_em 5934704400 5934704401 41 16

set_option maxHeartbeats 10000000 in
private theorem root_13 : (Bracket.mk 6083177852 6083177853).HasZero := by
  certify_em 6083177852 6083177853 42 16

set_option maxHeartbeats 10000000 in
private theorem root_14 : (Bracket.mk 6511254404 6511254405).HasZero := by
  certify_em 6511254404 6511254405 43 16

set_option maxHeartbeats 10000000 in
private theorem root_15 : (Bracket.mk 6707981052 6707981053).HasZero := by
  certify_em 6707981052 6707981053 43 16

set_option maxHeartbeats 10000000 in
private theorem root_16 : (Bracket.mk 6954640171 6954640172).HasZero := by
  certify_em 6954640171 6954640172 44 16

set_option maxHeartbeats 10000000 in
private theorem root_17 : (Bracket.mk 7206715767 7206715768).HasZero := by
  certify_em 7206715767 7206715768 45 16

set_option maxHeartbeats 10000000 in
private theorem root_18 : (Bracket.mk 7570469069 7570469070).HasZero := by
  certify_em 7570469069 7570469070 45 16

set_option maxHeartbeats 10000000 in
private theorem root_19 : (Bracket.mk 7714484006 7714484007).HasZero := by
  certify_em 7714484006 7714484007 46 16

set_option maxHeartbeats 10000000 in
private theorem root_20 : (Bracket.mk 7933737502 7933737503).HasZero := by
  certify_em 7933737502 7933737503 46 16

set_option maxHeartbeats 10000000 in
private theorem root_21 : (Bracket.mk 8291038085 8291038086).HasZero := by
  certify_em 8291038085 8291038086 47 16

set_option maxHeartbeats 10000000 in
private theorem root_22 : (Bracket.mk 8473549298 8473549299).HasZero := by
  certify_em 8473549298 8473549299 48 16

set_option maxHeartbeats 10000000 in
private theorem root_23 : (Bracket.mk 8742527461 8742527462).HasZero := by
  certify_em 8742527461 8742527462 48 16

set_option maxHeartbeats 10000000 in
private theorem root_24 : (Bracket.mk 8880911120 8880911121).HasZero := by
  certify_em 8880911120 8880911121 49 16

set_option maxHeartbeats 10000000 in
private theorem root_25 : (Bracket.mk 9249189927 9249189928).HasZero := by
  certify_em 9249189927 9249189928 50 16

set_option maxHeartbeats 10000000 in
private theorem root_26 : (Bracket.mk 9465134404 9465134405).HasZero := by
  certify_em 9465134404 9465134405 50 16

set_option maxHeartbeats 10000000 in
private theorem root_27 : (Bracket.mk 9587063422 9587063423).HasZero := by
  certify_em 9587063422 9587063423 50 16

set_option maxHeartbeats 10000000 in
private theorem root_28 : (Bracket.mk 9883119421 9883119422).HasZero := by
  certify_em 9883119421 9883119422 51 16

set_option maxHeartbeats 10000000 in
private theorem root_29 : (Bracket.mk 10131785100 10131785101).HasZero := by
  certify_em 10131785100 10131785101 52 16

set_option maxHeartbeats 10000000 in
private theorem root_30 : (Bracket.mk 10372553804 10372553805).HasZero := by
  certify_em 10372553804 10372553805 52 16

set_option maxHeartbeats 10000000 in
private theorem root_31 : (Bracket.mk 10544662305 10544662306).HasZero := by
  certify_em 10544662305 10544662306 53 16

set_option maxHeartbeats 10000000 in
private theorem root_32 : (Bracket.mk 10716861118 10716861119).HasZero := by
  certify_em 10716861118 10716861119 53 16

set_option maxHeartbeats 10000000 in
private theorem root_33 : (Bracket.mk 11102953554 11102953555).HasZero := by
  certify_em 11102953554 11102953555 54 16

set_option maxHeartbeats 10000000 in
private theorem root_34 : (Bracket.mk 11187465917 11187465918).HasZero := by
  certify_em 11187465917 11187465918 54 16

set_option maxHeartbeats 10000000 in
private theorem root_35 : (Bracket.mk 11432022091 11432022092).HasZero := by
  certify_em 11432022091 11432022092 55 16

set_option maxHeartbeats 10000000 in
private theorem root_36 : (Bracket.mk 11622668032 11622668033).HasZero := by
  certify_em 11622668032 11622668033 56 16

set_option maxHeartbeats 10000000 in
private theorem root_37 : (Bracket.mk 11879078286 11879078287).HasZero := by
  certify_em 11879078286 11879078287 56 16

set_option maxHeartbeats 10000000 in
private theorem root_38 : (Bracket.mk 12137012500 12137012501).HasZero := by
  certify_em 12137012500 12137012501 57 16

set_option maxHeartbeats 10000000 in
private theorem root_39 : (Bracket.mk 12294682929 12294682930).HasZero := by
  certify_em 12294682929 12294682930 57 16

set_option maxHeartbeats 10000000 in
private theorem root_40 : (Bracket.mk 12425681855 12425681856).HasZero := by
  certify_em 12425681855 12425681856 58 16

set_option maxHeartbeats 10000000 in
private theorem root_41 : (Bracket.mk 12751668387 12751668388).HasZero := by
  certify_em 12751668387 12751668388 58 16

set_option maxHeartbeats 10000000 in
private theorem root_42 : (Bracket.mk 12957870419 12957870420).HasZero := by
  certify_em 12957870419 12957870420 59 16

set_option maxHeartbeats 10000000 in
private theorem root_43 : (Bracket.mk 13108768853 13108768854).HasZero := by
  certify_em 13108768853 13108768854 59 16

set_option maxHeartbeats 10000000 in
private theorem root_44 : (Bracket.mk 13349773720 13349773721).HasZero := by
  certify_em 13349773720 13349773721 60 16

set_option maxHeartbeats 10000000 in
private theorem root_45 : (Bracket.mk 13475650975 13475650976).HasZero := by
  certify_em 13475650975 13475650976 60 16

set_option maxHeartbeats 10000000 in
private theorem root_46 : (Bracket.mk 13811604205 13811604206).HasZero := by
  certify_em 13811604205 13811604206 61 16

set_option maxHeartbeats 10000000 in
private theorem root_47 : (Bracket.mk 13973620895 13973620896).HasZero := by
  certify_em 13973620895 13973620896 61 16

set_option maxHeartbeats 10000000 in
private theorem root_48 : (Bracket.mk 14112370740 14112370741).HasZero := by
  certify_em 14112370740 14112370741 62 16

set_option maxHeartbeats 10000000 in
private theorem root_49 : (Bracket.mk 14311184580 14311184581).HasZero := by
  certify_em 14311184580 14311184581 62 16

set_option maxHeartbeats 10000000 in
private theorem root_50 : (Bracket.mk 14600098248 14600098249).HasZero := by
  certify_em 14600098248 14600098249 63 16

set_option maxHeartbeats 10000000 in
private theorem root_51 : (Bracket.mk 14742276534 14742276535).HasZero := by
  certify_em 14742276534 14742276535 63 16

set_option maxHeartbeats 10000000 in
private theorem root_52 : (Bracket.mk 15005352042 15005352043).HasZero := by
  certify_em 15005352042 15005352043 64 16

set_option maxHeartbeats 10000000 in
private theorem root_53 : (Bracket.mk 15092525761 15092525762).HasZero := by
  certify_em 15092525761 15092525762 64 16

set_option maxHeartbeats 10000000 in
private theorem root_54 : (Bracket.mk 15302469381 15302469382).HasZero := by
  certify_em 15302469381 15302469382 65 16

set_option maxHeartbeats 10000000 in
private theorem root_55 : (Bracket.mk 15611290929 15611290930).HasZero := by
  certify_em 15611290929 15611290930 66 16

set_option maxHeartbeats 10000000 in
private theorem root_56 : (Bracket.mk 15759759181 15759759182).HasZero := by
  certify_em 15759759181 15759759182 66 16

set_option maxHeartbeats 10000000 in
private theorem root_57 : (Bracket.mk 15884998817 15884998818).HasZero := by
  certify_em 15884998817 15884998818 66 16

set_option maxHeartbeats 10000000 in
private theorem root_58 : (Bracket.mk 16118896413 16118896414).HasZero := by
  certify_em 16118896413 16118896414 67 16

set_option maxHeartbeats 10000000 in
private theorem root_59 : (Bracket.mk 16303070968 16303070969).HasZero := by
  certify_em 16303070968 16303070969 67 16

set_option maxHeartbeats 10000000 in
private theorem root_60 : (Bracket.mk 16553706918 16553706919).HasZero := by
  certify_em 16553706918 16553706919 68 16

set_option maxHeartbeats 10000000 in
private theorem root_61 : (Bracket.mk 16718443997 16718443998).HasZero := by
  certify_em 16718443997 16718443998 68 16

set_option maxHeartbeats 10000000 in
private theorem root_62 : (Bracket.mk 16909451541 16909451542).HasZero := by
  certify_em 16909451541 16909451542 69 16

set_option maxHeartbeats 10000000 in
private theorem root_63 : (Bracket.mk 16991197647 16991197648).HasZero := by
  certify_em 16991197647 16991197648 69 16

theorem certified : Certificate rows := by
  refine ⟨?_, by decide⟩
  unfold rows
  refine List.forall_mem_cons.mpr ⟨root_0, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_1, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_2, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_3, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_4, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_5, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_6, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_7, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_8, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_9, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_10, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_11, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_12, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_13, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_14, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_15, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_16, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_17, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_18, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_19, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_20, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_21, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_22, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_23, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_24, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_25, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_26, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_27, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_28, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_29, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_30, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_31, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_32, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_33, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_34, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_35, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_36, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_37, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_38, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_39, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_40, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_41, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_42, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_43, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_44, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_45, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_46, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_47, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_48, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_49, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_50, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_51, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_52, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_53, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_54, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_55, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_56, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_57, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_58, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_59, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_60, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_61, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_62, ?_⟩
  refine List.forall_mem_cons.mpr ⟨root_63, ?_⟩
  simp

#print axioms certified
end ZeroBandOrdinates
end MertensZeroReplay
