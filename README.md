# The sharp half-gap threshold for spectral-subspace rotation

For a self-adjoint operator `A`, possibly unbounded, suppose its real spectrum splits into
nonempty closed sets `σ, τ` with pairwise distance at least `d > 0`. If `V` is bounded and
self-adjoint and `‖V‖ < d/2`, then

    ‖E_A(σ) − E_{A+V}(O_{d/2}(σ))‖ < 1.

The constant `1/2` is optimal: the two-dimensional diagonal example reaches projection distance
one at `‖V‖ = d/2`. The Lean statement covers every complex Hilbert space and every positive
lower gap bound. It produces both spectral measures and asserts the inequality for every representing pair.

The paper is [paper/paper.pdf](paper/paper.pdf). The proof map is [BLUEPRINT.md](BLUEPRINT.md).
The operator development is local on `operator-case`; the submitted `main` is unchanged.
No new submission or catalog-status change is made by this branch.

The independently readable statement is [lean/Challenge.lean](lean/Challenge.lean), which imports only Mathlib.
[lean/Solution.lean](lean/Solution.lean) proves the four Comparator targets in namespace `NLA.SP01`:

- `half_gap_threshold`, `half_gap_threshold_sharp`: the original Hermitian-matrix results;
- `operator_half_gap_threshold`, `operator_half_gap_threshold_sharp`: the full operator result and sharpness.

The boundary defines the real resolvent spectrum, the unchanged-domain sum `A+V`, a strongly
countably additive PVM and its intrinsic representation. Claude reviewed these definitions and the
quantifiers; the user requested the existence-plus-universal conclusion. See
[notes/operator-statement.md](notes/operator-statement.md) and [notes/operator-route-2.md](notes/operator-route-2.md).

The reusable spectral/Stone port is under [lean/Spectral/](lean/Spectral/README.md), with its Apache-2.0 license.
Pins: Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Only `propext`, `Classical.choice` and `Quot.sound` are permitted. Solution and proof/library files
have no admitted proofs; Challenge has one deliberate placeholder per selected theorem.

Current evidence, resources, exact audit roots and reproduction commands:
[notes/verification-2.md](notes/verification-2.md). Block 1 records remain historical.
Local checks do not replace the required Linux Palomar preflight or external catalog review.

Attribution, AI assistance and sources: [formalization.yaml](formalization.yaml).
Repository conventions and submission requirements: [TEMPLATE.md](TEMPLATE.md).
