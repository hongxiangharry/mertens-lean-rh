# Explicit Mertens Lower Bound in Lean 4 (Under RH)

[![arXiv](https://img.shields.io/badge/arXiv-2612.43941-b31b1b.svg)](https://arxiv.org/abs/2612.43941)
[![License](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Formal Lean 4 verification and numerical certificate suite accompanying the paper:

> **A Fewer-Zeta-Zeros Proof of an Explicit Mertens Lower Bound for Lean Using the Riemann Hypothesis**  
> Hongxiang Lin  
> 📄 [arXiv:2612.43941](https://arxiv.org/abs/2612.43941) · [PDF](https://arxiv.org/pdf/2612.43941)

## Main Formalized Result

The public Lean 4 entry point is `MertensFullGrid.PureMathlib.globalMertensStrictLower`
in [`inputs/runs/mertens-full-grid-20261130/left-cert/PureMathlibMertensLower.lean`](inputs/runs/mertens-full-grid-20261130/left-cert/PureMathlibMertensLower.lean):

```lean
theorem globalMertensStrictLower (hRH : RiemannHypothesis) :
    ∀ x : ℝ, (10 : ℝ) ^ 12 < x →
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))) -
        2964e-9 / Real.log x ≤
      ∑ p ∈ (Finset.range ⌈x⌉₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)
```

- **Statement**: Pure Lean + Mathlib types only (no custom definitions in the public signature), taking Mathlib's `RiemannHypothesis` as its first argument.
- **Axioms**: Strictly `[Classical.choice, Quot.sound, propext]` (zero `sorryAx`, zero custom axioms).

---

## Distribution Layout

This artifact is split into two lightweight components:

1. **This GitHub repository** (913 files, verifier & Lean 4 formalization only; no offline certificate-generation heuristics or FLINT/Arb dependency):
   All static Lean 4 sources, upstream patches, certificate-to-Lean renderers, audit checkers, and the one-click runner (`run.sh`).
2. **GitHub Release data archive** (`mertens-data-v1.tar.xz`, 371.45 MiB compressed, 515 files):
   Attached to the GitHub Release alongside `SHA256SUMS.txt` (SHA-256: `4ecf9161ebbf0008d5bbee7fc2f453164b0034a79b4dcc3b2b416757c16a1d29`). Contains all static numerical certificates consumed by Lean 4:
   - `zeros/000001/manifest.json` .. `zeros/065025/manifest.json` (69 Range-2 zero manifests, 65,536 pairs; `000001` & `000129` also supply Ranges 3–4)
   - `midpoints/000001.json` .. `midpoints/061441.json` (16 aggregated midpoint files for Range 2)
   - `left/narrow/*/manifest.json` (176 files) and `left/coverage/*/manifest.json` (237 files), completing the 2,001,052 pairs of Range 1
   - `inputs/moment0.bin` .. `moment6.bin` and `horner.bin` (Range-2 fixed-point FFT moments & Horner bounds)
   - `left-cert/amps.bin` and `left-cert/band0..4/horner_refs.bin` (Range-1 amplitudes & Horner references)
   - `right/cells.tsv` and `right/cells.json` (the 26 exact rational phase cells covering $[X_2-1, X_3]$ in Proposition 5.4)
   - `DATA_SHA256SUMS.txt` (per-file SHA-256 checksums for every file in the data archive)

---

## Quick Start (One-Click Runner)

All scripts resolve paths strictly relative to the repository root (`./`).

### 1. Download & verify the numerical certificate data (seconds, Python 3 only)

```bash
# Option A: automatic download via GitHub CLI (`gh`)
./run.sh fetch-data v1.0.0

# Option B: manual download from GitHub Releases, then:
mkdir -p data && tar -xJf mertens-data-v1.tar.xz -C data

# Verify SHA-256 of all repo inputs + Release data and recompute all 26 Range-3 cells in exact arithmetic:
./run.sh check-data
```

### 2. Configure Lean 4.36.0 & Mathlib for full proof rebuild / audit

Pinned reference toolchain used in our verification experiments:
- **Lean**: `4.36.0` (commit `611c117b`)
- **Mathlib**: revision `fc4f59e5` (prebuilt `.olean`s)
- **Python**: Python 3.9+ (standard library only — **no `python-flint` or Arb required**, as all numerical certificates are supplied in `mertens-data-v1.tar.xz` and independently checked by the Lean 4 kernel)

Point `./run.sh` to your Lean binary and prebuilt Mathlib directory:

```bash
export MERTENS_LEAN_BIN=/path/to/lean-4.36.0/bin/lean
export MERTENS_MATHLIB_DIR=/path/to/mathlib-fc4f59e5   # or set MERTENS_MATHLIB_LEAN_PATH directly

./run.sh check-env
./run.sh dry-run
```

### 3. Full isolated rebuild and hard-gated verification

```bash
# One-click end-to-end (check-env -> check-data -> 15-stage build -> kernel/axiom verification):
./run.sh all --jobs 12 --fft-jobs 8

# Or run stages separately / resume an interrupted build:
./run.sh build --jobs 12 --fft-jobs 8
./run.sh resume --jobs 12 --fft-jobs 8
./run.sh verify
```

> **Resource note**: An isolated full rebuild from an empty `work/build/` tree took **744.25 CPU core-hours** (~77.35 active wall hours on a 24-core / 188 GiB workstation, peak anonymous RAM 70.6 GiB during Stage S06 and 38.1 GiB during Stage S10, ~481 GiB temporary build space). Once compiled, the `trustLevel = 0` kernel replay of the 13+1 top-level certificate modules (`PureMathlibMertensLower` + 13 certificate modules) completes in ~250 seconds under a 24 GiB memory cap.

---

## Repository Directory Structure

```text
.
├── README.md
├── run.sh                                 One-click CLI runner (relative paths)
├── inputs_manifest.sha256                 SHA-256 manifest of all static repository inputs
├── scripts/
│   ├── build_proof.py                     15-stage Lean verification build from ./data + ./inputs
│   ├── verify_proof.py                    Fixed-type, axiom & trustLevel=0 kernel replay audit
│   └── verify_data.py                     Offline SHA-256 & 26-cell exact rational verifier
└── inputs/
    ├── audit/
    │   ├── CheckFixedTypes.lean           Verifies Mathlib-only signature, RH premise & axioms
    │   ├── KernelReplayModule.lean        Standalone trustLevel=0 kernel .olean replayer
    │   ├── AuditRemoteGlobal.lean         Full import-closure constant & axiom audit (9/9)
    │   └── AuditPureSigRemote.lean        Public Mathlib-only import closure check
    ├── upstream-lean/Conjectures/
    │   ├── Goldbach/
    │   │   ├── MertensAbelBridge.lean     Abel reduction (Lemma 2.1, Props. 2.7 & 2.9)
    │   │   ├── RhSchoenfeldPsi.lean       Power weights & spectral bounds (Sec. 2.1-2.2)
    │   │   ├── ZetaTruncatedExplicitPsi.lean Prime-power & weighted integral (Sec. 2.3)
    │   │   └── ZetaZeroCountExplicit.lean Closed zero-count bound N_+(t) (Sec. 3.1)
    │   └── Cuts/                          Auxiliary analytic cut lemmas
    ├── right-static/
    │   ├── Zero256.lean, FourRoots.lean   256-pair & 4-pair root wrappers (Ranges 3-4)
    │   └── PhaseBand.lean, CertificateBudget.lean, MertensPhaseZeros.lean
    └── runs/
        ├── mertens-buthe-20261129/        Patched Mercuri-Mehta Hardy-Z checker + upstream deps
        ├── mertens-theta-followup-20261130/formal/Conjectures/Goldbach/
        │   └── RHFourWheelMertensLower.lean Ranges 4-5 & conditional global assembly
        ├── mertens-kernel-20261130/
        │   ├── integration/render_band.py   Renders 26-cell Band256.lean from data/right/cells.json
        │   ├── phases/MertensPhase*.lean    Phase-saving inequalities (Sec. 3.2, 5.2)
        │   └── zeros/MertensZeroRS.lean     Zero-bracket interface for Hardy's Z
        ├── mertens-adaptive-20261130/
        │   ├── fft/Fixed{Complex,Radix}.lean Fixed-point arithmetic & radix-2 butterflies
        │   └── zeros/BracketError.lean      Bracket drift & omission error lemmas
        └── mertens-full-grid-20261130/
            ├── left/                        Backward smoothing, tail & Taylor bounds
            ├── fft/                         Four-step FFT & Range-2 certificate (MiddleCertified)
            ├── margins/                     Horner checks, interpolation & midpoint budgets
            └── left-cert/
                ├── PureMathlibMertensLower.lean Public entry point (Theorem 1.1)
                ├── GlobalMertensLower.lean      Joins Ranges 1-5 (Theorems 1.2 & 1.1)
                ├── LeftCertified.lean           Combines 5 grids + bridge (Prop. 5.1)
                └── Band1Bridge.lean, Left*.lean, gen_left_geometry.py, replay_left_*.py
```

---

## Citation

If you find this paper, Lean 4 formalization, or numerical certificate suite helpful for your research, please consider citing our work:

```bibtex
@misc{lin2026fewerzetazerosproofexplicitmertens,
  title         = {A Fewer-Zeta-Zeros Proof of an Explicit Mertens Lower Bound for Lean Using the Riemann Hypothesis},
  author        = {Hongxiang Lin},
  year          = {2026},
  eprint        = {2612.43941},
  archivePrefix = {arXiv},
  primaryClass  = {math.NT},
  url           = {https://arxiv.org/abs/2612.43941}
}
```

---

## License & Third-Party Attribution

This repository is licensed under the **Apache License, Version 2.0** (see [`LICENSE`](LICENSE)).

The `inputs/runs/mertens-buthe-20261129/` directory vendors pinned snapshots of upstream Lean libraries (`zeta-1e4` by Mercuri and Mehta, `PrimeNumberTheoremAnd`, and `LeanArchitect`) together with our Lean 4.36 compatibility patch (`zeta-lean436.patch`); their original copyright and Apache-2.0 license headers are preserved intact. `RhSchoenfeldPsi.lean`, `ZetaTruncatedExplicitPsi.lean`, `ZetaZeroCountExplicit.lean`, and `RHFourWheelMertensLower.lean` build on Andrew V. Sutherland's and James Sundstrom's upstream Apache-2.0 formalizations, as noted in file headers.
