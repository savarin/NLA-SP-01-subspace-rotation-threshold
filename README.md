# The sharp half-gap threshold for spectral-subspace rotation

Let A be a self-adjoint operator, possibly unbounded, on a complex Hilbert space, whose spectrum splits into two
nonempty closed parts at distance at least d > 0, and let V be a bounded self-adjoint operator with ‖V‖ < d/2.
Then the spectral subspace of each part turns by less than a right angle: the spectral projection P of A for the
part and the spectral projection Q of A + V for the points within d/2 of it satisfy ‖P − Q‖ < 1. The constant 1/2
is sharp: for A = diag(0, d) and V = diag(d/2, −d/2), both eigenvalues meet at the midpoint d/2 and ‖P − Q‖ = 1.
This answers a question of Kostrykin, Makarov and Motovilov; the best earlier constant was 0.4548.

The Lean statement covers every complex Hilbert space and every positive lower gap bound.
It produces both spectral measures and asserts the inequality for every representing pair.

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
[notes/verification-3.md](notes/verification-3.md). Earlier blocks remain historical.
Local checks do not replace the required Linux Palomar preflight or external catalog review.

Attribution, AI assistance and sources: [formalization.yaml](formalization.yaml).
Repository conventions and submission requirements: [TEMPLATE.md](TEMPLATE.md).
