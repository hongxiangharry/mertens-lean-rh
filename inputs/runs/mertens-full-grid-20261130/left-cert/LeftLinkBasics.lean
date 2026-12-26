module
public import LeftBucketFast
public import FastFFT
@[expose] public section

namespace MertensFullGrid.LeftCoeff

open MertensFullGrid.Fast

/-- Extract all `(gammaCode w, amp)` pairs from a list of unpacked bins. -/
def bucketAmpPairs (bins : List (Nat × List (Nat × Pair) × List Pair)) : List (Nat × Pair) :=
  (bins.map (fun (_, items, _) => items.map (fun (w, amp) => (gammaCode w, amp)))).flatten

/-- Extract the `p`-th moment witness of each bin. -/
def bucketWitnesses (p : Nat) (bins : List (Nat × List (Nat × Pair) × List Pair)) : List Pair :=
  bins.map (fun (_, _, ws) => ws.getD p (0, 0))

/-- Check that a list of FFT packed input words unpacks to `expected`. -/
def checkWordsEq (words : List Nat) (expected : List Pair) : Bool :=
  words.map Fast.unpack == expected

theorem checkWordsEq_sound {words : List Nat} {expected : List Pair}
    (h : checkWordsEq words expected = true) :
    words.map Fast.unpack = expected := by
  simpa [checkWordsEq] using h

#print axioms checkWordsEq_sound

end MertensFullGrid.LeftCoeff
