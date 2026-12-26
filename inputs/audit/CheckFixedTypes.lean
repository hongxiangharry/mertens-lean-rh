module
import PureMathlibMertensLower
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.Chebyshev
public meta import Lean.Util.CollectAxioms
public meta import Lean.Util.FoldConsts
public meta import Lean.Elab.Command
public meta import Lean.Meta.Basic

namespace MertensFixedTypeCheck

-- Fixed expected Lean types checked directly by Lean's type checker & kernel:
public theorem check_globalMertensStrictLower (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (10 : ℝ) ^ 12 < x →
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
        2964e-9 / Real.log x ≤
      ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
  @MertensFullGrid.PureMathlib.globalMertensStrictLower hRH

public theorem check_frozenWindowMertensLower (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (10 : ℝ) ^ 12 < x → x ≤ (10 : ℝ) ^ 15 →
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
        2964e-9 / Real.log x ≤
      ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
  @MertensFullGrid.PureMathlib.frozenWindowMertensLower hRH

public theorem check_globalChebyshevGap (hRH : RiemannHypothesis) {t : ℝ}
    (ht : (10 : ℝ) ^ 12 < t) (hu : t < 118098000000000) :
    t - Chebyshev.psi t ≤ 2964e-9 * t + 0.83865 * Real.sqrt t :=
  @MertensFullGrid.PureMathlib.globalChebyshevGap hRH t ht hu

end MertensFixedTypeCheck

run_cmd do
  let env ← Lean.getEnv
  let mut nonLib : Array Lean.Name := #[]
  for m in env.header.moduleNames do
    let r := m.getRoot.toString
    if !(r ∈ ["Init", "Std", "Lean", "Mathlib", "Batteries", "Qq", "Aesop",
              "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Lake",
              "PureMathlibMertensLower"]) then
      nonLib := nonLib.push m
  if !nonLib.isEmpty then
    throwError "NON-MATHLIB PUBLIC IMPORTS LEAKED: {nonLib}"
  Lean.logInfo s!"PUBLIC_IMPORT_CLOSURE_OK | non_mathlib_public_modules=0 (excluding self)"

  let pairs : List (Lean.Name × Lean.Name) := [
    (`MertensFullGrid.PureMathlib.globalMertensStrictLower, `MertensFixedTypeCheck.check_globalMertensStrictLower),
    (`MertensFullGrid.PureMathlib.frozenWindowMertensLower, `MertensFixedTypeCheck.check_frozenWindowMertensLower),
    (`MertensFullGrid.PureMathlib.globalChebyshevGap, `MertensFixedTypeCheck.check_globalChebyshevGap)
  ]
  for (actualName, expectedName) in pairs do
    let some actualInfo := env.find? actualName | throwError "missing {actualName}"
    let some expectedInfo := env.find? expectedName | throwError "missing {expectedName}"
    let exactStructEq := (actualInfo.type == expectedInfo.type) && (actualInfo.levelParams == expectedInfo.levelParams)
    let defEq ← Lean.Elab.Command.liftTermElabM <| Lean.Meta.isDefEq actualInfo.type expectedInfo.type
    if !defEq then
      throwError "TYPE MISMATCH (isDefEq=false) for {actualName}"
    let mut bad : Array (Lean.Name × Option Lean.Name) := #[]
    for c in actualInfo.type.getUsedConstantsAsSet do
      let m? := (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i]!
      let ok := match m? with
        | some m => m.getRoot.toString ∈ ["Init", "Std", "Mathlib", "Batteries", "Qq", "Aesop"]
        | none => false
      if !ok then bad := bad.push (c, m?)
    if !bad.isEmpty then
      throwError "NON-MATHLIB CONSTANTS IN PUBLIC SIGNATURE OF {actualName}: {bad}"
    let rhPresent := actualInfo.type.getUsedConstantsAsSet.contains `RiemannHypothesis
    if !rhPresent then
      throwError "RiemannHypothesis NOT IN TYPE OF {actualName}"
    let axs := (← Lean.collectAxioms actualName).toList.mergeSort (fun a b => a.toString < b.toString)
    Lean.logInfo s!"FIXED_TYPE_OK {actualName} | levelParams={actualInfo.levelParams} | exact_expr_eq={exactStructEq} | isDefEq={defEq} | rh_present={rhPresent} | type_consts={actualInfo.type.getUsedConstantsAsSet.size} | non_mathlib_in_type=0 | axioms={axs}"
