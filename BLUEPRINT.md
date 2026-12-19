# Blueprint

## Target

`lean/Challenge.lean` imports only Mathlib and defines every operator notion inline.
All four selected statements are proved in `lean/Solution.lean` and checked by Comparator:

- `NLA.SP01.half_gap_threshold`, `half_gap_threshold_sharp`: original matrix results, unchanged.
- `NLA.SP01.operator_half_gap_threshold`: arbitrary complex Hilbert space, unbounded self-adjoint `A`.
- `NLA.SP01.operator_half_gap_threshold_sharp`: the two-dimensional matrix example as operators.

Both operator conclusions assert existence of representing PVMs **and** the bound for every such pair.
Claude's statement review, relayed by the user in block 2, confirms fidelity and greater generality
(any Hilbert space, any lower gap bound). Comparison: [operator-statement.md](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523/notes/operator-statement.md).

## Proof route

The matrix theorems keep their original proof. The operator proof follows the paper's steps 1–7, one row each under
Key lemmas, on the Spectral and Stone foundation in `lean/Spectral/`.

The window proof uses real `infDist` and nearest points of nonempty closed sets.
Scalar support makes the two component projections complementary and identifies the open `d/2` window.
The cross gaps are `d-‖V‖>‖V‖`. The checked conditional score argument then supplies the strict bound.
The sharpness bridge preserves self-adjointness, the real resolvent spectrum, every Borel projection
and the operator norm. It invokes the original matrix example, whose midpoint is outside the open window.

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Matrix proof | `lean/Proof/{SmallMoves,SpeedLimit,Score,Kernel,BlindSpot,Main}.lean` | `Proof.half_gap_threshold` | proved, unchanged |
| Matrix sharpness | `lean/Proof/Sharpness.lean` | `Proof.half_gap_threshold_sharp` | proved, unchanged |
| Spectral/Stone foundation (supporting) | `lean/Spectral/` | `spectral_theorem_intrinsic`, `stone_theorem_intrinsic`: reusable licensed port from d19e279 on current pins | proved |
| 1, common domain | `lean/Proof/OperatorPerturbation.lean` | `boundedPerturbation_isSelfAdjoint`, `boundedPerturbation_spectral_representations`: `A+V` self-adjoint on `A.domain`; both PVMs exist | proved |
| 2, spectral displacement | `lean/Proof/Operator{Resolvent,Support,Inverse}.lean` | `not_mem_spectrum_boundedPerturbation_of_resolvent`, `scalarMeasure_support_subset_spectrum`, `perturbed_spectrum_approximation`: two-sided resolvent; scalar support; approximation | proved |
| 2, closed neighborhoods | `lean/Proof/OperatorWindow.lean` | `perturbed_spectrum_subset_neighborhoods`: perturbed spectrum in the closed `‖V‖` neighborhoods | proved |
| 3–4, every vector | `lean/Spectral/Stone/{Calculus,Relative}.lean` | `relative_hasDerivAt_on_domain`, `continuous_relativeVelocity_apply`, `relative_sub_eq_integral`: Duhamel, strong continuity, global derivative | proved |
| 5, score | `lean/Proof/OperatorVelocity.lean` | `score_drift`: scaled velocity and positive score in every Hilbert space | proved |
| 6, cancellation | `lean/Proof/OperatorBlindSpot.lean` | `integral_kernel_inner_phaseGroups_eq_zero`: finite spectral phases and dominated convergence | proved |
| 7, uniform angle | `lean/Proof/OperatorGeometry.lean` | `norm_sub_projections_lt_one`: strict projection bound without norm attainment | proved |
| Assembly | `lean/Proof/OperatorMain.lean`, `OperatorWindow.lean` | `half_gap_of_spectral_components`, `Proof.Operator.half_gap_threshold`: complementary projections, window equality, cross gaps | proved |
| Operator sharpness | `lean/Proof/Operator{Bounded,Matrix}.lean`, `lean/Spectral/PVM/Eigenvector.lean` | `Proof.Operator.half_gap_threshold_sharp`: matrix/operator bridge | proved |
| The statements | `lean/Challenge.lean`, restated in `lean/Solution.lean` | `NLA.SP01.half_gap_threshold`, `half_gap_threshold_sharp`, `operator_half_gap_threshold`, `operator_half_gap_threshold_sharp` | proved; Comparator accepts |

## Pitfalls

- Public exposed definitions need public data helpers; use typed tactic terms for private proof arguments.
- Import the bounded-operator C-star instance explicitly; phase-formula transport is algebraic.
- Finite nearest-point phase representatives stay in their sets; convergence is needed only almost everywhere.
- Keep closed perturbation neighborhoods and the open half-gap window distinct at their endpoints.

## Code mapping

    lean/Challenge.lean            the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► lean/Proof.lean ──► Main · Sharpness · OperatorWindow · OperatorMatrix · …

Each line: a file under `lean/Proof/` ──► the files it imports (`Spectral.…` from the port).

    OperatorMatrix       ──► OperatorBounded · Main · Sharpness · Spectral.PVM.Eigenvector
    OperatorBounded      ──► OperatorWindow
    OperatorWindow       ──► OperatorInverse · OperatorMain · Spectral.PVM.Projections
    OperatorMain         ──► OperatorVelocity · OperatorGeometry · OperatorBlindSpot
                         ──► Spectral.Stone.Representation
    OperatorVelocity     ──► OperatorPerturbation · SpeedLimit · Score · Spectral.Stone.Relative
    OperatorBlindSpot    ──► BlindSpot · Spectral.PVM.PhaseApprox
    OperatorInverse      ──► OperatorSupport
    OperatorSupport      ──► OperatorResolvent · Spectral.Spectral.Intrinsic · Spectral.PVM.Localization
    OperatorResolvent    ──► OperatorDefs
    OperatorPerturbation ──► OperatorDefs · Spectral.Spectral.Intrinsic
    Main                 ──► SmallMoves · SpeedLimit · Score · BlindSpot
    Score, BlindSpot     ──► Kernel
    Sharpness, SmallMoves, SpeedLimit, Kernel ──► Defs

`Proof/OperatorChecks.lean` imports `Solution` and the port and prints their axioms; nothing imports it. The port's
own files are listed in `lean/Spectral/README.md`. Run records: [verification/](verification/); the README's
Verification table lists each run.
