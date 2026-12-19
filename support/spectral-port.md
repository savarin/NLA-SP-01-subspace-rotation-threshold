# Spectral-theory port

Source: supplied local `lean-spectral-theory`, commit
`d19e279f0ab244657f02ce678e8d67fa69e2f407`, Apache-2.0.
The original checkout was not edited. The license is retained byte for byte in
`lean/Spectral/LICENSE`; copyright notices remain, and ported files carry a dated change notice.
The two standalone upstream Challenge/Solution files were not copied; they contain boundary holes.

Current pin: Lean `v4.37.0-rc1`, Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
The port is a separate `Spectral` library, without SP-01-specific assumptions or renamed modules.
A project on these pins can copy `lean/Spectral.lean` and `lean/Spectral/` unchanged.

Compatibility changes:

- Add `module`, public imports and exposed public sections after module docstrings.
- Expose data helpers referenced by public definitions; wrap private proof arguments in typed tactics.
- Import `Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap` explicitly for the C-star instance.
- Register the normal CFC instance locally; adapt implicit positivity arguments.
- Use `Complex.re_ofReal_mul`, the current norm/measure names and explicit derivative conversion goals.
- Export the existing adjoint-of-group and generator-uniqueness lemmas for downstream use.

Both `spectral_theorem_intrinsic` and `stone_theorem_intrinsic` retain their upstream statements.
`Spectral.BoundaryCheck` elaborates the supplied surface signatures.
`Spectral.AxiomCheck` also audits the intrinsic/coordinate-integral equivalence.
Status: Lean-kernel and NanoDa replay checked. Claude reviewed the operator boundary in block 2
(user relay); the port capstone surface signatures are checked by `Spectral.BoundaryCheck`.
Current evidence and limits: `verification-2.md`; block 1 records in `verification.md` are historical.

Reusable extensions with Lean proofs on the same pins:

- `PVM/Convergence.lean`: simple/constant integrals, scalar multiplication, AE congruence, bounded convergence.
- `PVM/PhaseApprox.lean`: finite representatives in a chosen Borel set, norm bound one, strong convergence.
- `PVM/Localization.lean`: bounded spectral support gives the actual coordinate domain and shifted norm bound.
- `PVM/Projections.lean`, `Eigenvector.lean`: scalar-a.e. set congruence and eigenvector spectral support.
- `Stone/Calculus.lean`: generator-domain invariance, strong joint continuity, relative derivative on the domain.
- `Stone/Relative.lean`: bounded velocity, strong integral and derivative on every vector by density.
- `Stone/Representation.lean`: intrinsic representations generate the same canonical unitary group.

All extensions are generic Hilbert-space results. SP-01-specific arguments live under `lean/Proof/Operator*`.
Source hashes and the upstream-to-port correspondence are recorded in `source-hashes-2.json` (block 1: `source-hashes.json`).
