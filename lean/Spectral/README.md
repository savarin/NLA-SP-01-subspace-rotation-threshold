# Reusable unbounded spectral theory

Port of `savarin/lean-spectral-theory`, immutable upstream revision
`d19e279f0ab244657f02ce678e8d67fa69e2f407`, from Lean 4.33.0 to this project's
Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
The supplied upstream checkout is `../../../sources/lean-spectral-theory/`.

Copyright and authorship notices are preserved. The Apache-2.0 license is
retained in [LICENSE](LICENSE). Every source carries a dated port notice.
This library has no SP-01 assumptions and keeps the upstream module names,
so another project on the same pins can reuse it without renaming declarations.

`../Spectral.lean` imports the reusable library. Its subfolders are:

- `Cayley/`: Cayley transform and inverse for partial linear operators;
- `PVM/`: projection-valued measures, bounded and unbounded integrals;
- `Spectral/`: existence, uniqueness, intrinsic moments and functional calculus;
- `Stone/`: strongly continuous unitary groups and self-adjoint generators.

`Helpers.lean` supplies shared imports. `BoundaryCheck.lean` checks the upstream
surface signatures. Port changes and check results are recorded in
`../../notes/spectral-port.md`; raw helper output stays local (`notes/builds/`, not published).

The port adds `module`, public imports, and exposed public definitions. Helpers
used by exposed definitions must themselves be public; proof-only helpers stay
private where possible. Statement signatures and proof obligations are retained.

Check only through the resource guard (`BUILD_GUARD`, see `scripts/operator_build.py`), from the project root.

Generic extensions on the same pins:

- `PVM/Convergence.lean`, `PhaseApprox.lean`, `Localization.lean`: bounded convergence and spectral support.
- `PVM/Projections.lean`, `Eigenvector.lean`: scalar-a.e. set congruence and eigenvector support.
- `Stone/Calculus.lean`, `Relative.lean`, `Representation.lean`: orbit calculus and representation independence.
- `AxiomCheck.lean`: capstone axiom report; downstream operator audit roots are in `notes/operator-roots.json`.
