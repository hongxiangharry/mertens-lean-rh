module
public import LeftCoeffBasics
@[expose] public section

namespace MertensFullGrid.LeftCoeff

def ampCoeffsRevLit : List Int := [
  (-51),
  (1715),
  (-56431),
  (1800142),
  (-55618202),
  (1662586966),
  (-48030290142),
  (1339306167394),
  (-36000549779561),
  (931514225546127),
  (-23166353783147161),
  (552833442552375419),
  (-12636192972625723872),
  (276100816451872066583),
  (-5754522279733754650908),
  (114131358548052800576333),
  (-2148354984433935069672163),
  (38267573160229468428535391),
  (-642895229091855069599394583),
  (10148560402092855027247585914),
  (-149886430553986781940887422733),
  (2060938420117318251687202062570),
  (-26230125346947686839655298978165),
  (306892466559287936023966998044524),
  (-3273519643299071317588981312474923),
  (31507626566753561431793945132571130),
  (-270065370572173383701090958279181121),
  (2025490279291300377758182187093858401),
  (-12963137787464322417652365997400693770),
  (68056473384187692692674921486353642291),
  (-272225893536750770770699685945414569165),
  (680564733841876926926749214863536422912)
]

theorem ampCoeffsRevLit_eq : ampCoeffsRevLit = ampCoeffs.reverse := by decide +kernel

def ampPolyFast (gCode : Nat) : Pair :=
  let a : Pair :=
    ((486 : Int) * (ampScale : Int) / 200000000,
     (486 : Int) * (gCode : Int) * (ampScale : Int) / ((100000000 : Int) * denominator))
  let z : Pair :=
    ((ampScale : Int) / 2, (gCode : Int) * (ampScale : Int) / denominator)
  let s := ampCoeffsRevLit.foldl (fun acc c => add (c, 0) (ampCMul a acc)) (0, 0)
  let q := ampCDiv s z
  (q.1 / (2^68 : Int), q.2 / (2^68 : Int))

theorem ampPolyFast_eq (gCode : Nat) : ampPolyFast gCode = ampPoly gCode := by
  unfold ampPolyFast ampPoly
  rw [ampCoeffsRevLit_eq]

def bucketFastGuard (originNum centerNum : Int) (m : Nat) (items : List (Nat × Pair)) : Bool :=
  items.all (fun (w, _) => decide (bin w = m) && rowGuard originNum centerNum w)

theorem bucketGuard_of_fast {originNum centerNum : Int} {m : Nat} {items : List (Nat × Pair)}
    (hf : bucketFastGuard originNum centerNum m items = true)
    (ha : ∀ item ∈ items, ampPoly (gammaCode item.1) = item.2) :
    bucketGuard originNum centerNum m items = true := by
  unfold bucketGuard
  rw [List.all_eq_true]
  intro item hmem
  have h1 := List.all_eq_true.mp hf item hmem
  have h2 := ha item hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
  refine ⟨h1, ?_⟩
  rw [h2]
  simp [l1Distance]

#print axioms ampCoeffsRevLit_eq
#print axioms ampPolyFast_eq
#print axioms bucketGuard_of_fast

end MertensFullGrid.LeftCoeff
