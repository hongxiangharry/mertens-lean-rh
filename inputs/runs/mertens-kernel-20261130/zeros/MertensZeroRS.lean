module

public import MertensZeroReplay
public import Zeta.Zeros.BuildCertsRS
public meta import Zeta.Zeros.BuildCertsRS

@[expose] public section

namespace MertensZeroReplay

open Lean Elab Tactic Meta Zeta.Certificates

/-- Prove a sign change using the first-order Riemann–Siegel approximant.
The full correction is used for a narrow high-ordinate interval. -/
elab "certify_rs " lo:num hi:num : tactic => do
  let r : RowRS := ⟨lo.getNat, 8, hi.getNat, 8⟩
  let proof ← liftMetaM do
    let interval ← buildIntervalRS r
    let cert ← withPrecisionRetries "RS" precisionStepRS (batchPrecRS #[r]) 2 fun D =>
      buildCertRS r D true (r.lm, 100000000)
    pure <| mkApp2 (mkConst ``riemannZeta.exists_zero_of_zIntervalRS_certificate) interval cert
  liftMetaFinishingTactic (·.assign proof)

end MertensZeroReplay
