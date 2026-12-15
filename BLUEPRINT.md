# Blueprint

## Selected targets

`lean/Challenge.lean` imports only Mathlib and defines every operator notion inline.
All four selected statements are proved in `lean/Solution.lean` and checked by Comparator:

- `NLA.SP01.half_gap_threshold`, `half_gap_threshold_sharp`: original matrix results, unchanged.
- `NLA.SP01.operator_half_gap_threshold`: arbitrary complex Hilbert space, unbounded self-adjoint `A`.
- `NLA.SP01.operator_half_gap_threshold_sharp`: the two-dimensional matrix example as operators.

Both operator conclusions assert existence of representing PVMs **and** the bound for every such pair.
Claude's statement review, relayed by the user in block 2, confirms fidelity and greater generality
(any Hilbert space, any lower gap bound). Comparison: `notes/operator-statement.md`.

## Proof map

| Paper step | File under `lean/` | Checked content |
| --- | --- | --- |
| Matrix proof | `Proof/{SmallMoves,SpeedLimit,Score,BlindSpot,Kernel,Main,Sharpness}.lean` | unchanged |
| Spectral/Stone foundation | `Spectral/` | reusable licensed port from d19e279 on current pins |
| 1, common domain | `Proof/OperatorPerturbation.lean` | `A+V` self-adjoint on `A.domain`; both PVMs exist |
| 2, spectral displacement | `Proof/Operator{Resolvent,Support,Inverse}.lean` | two-sided resolvent; scalar support; approximation |
| 2, closed neighborhoods | `Proof/OperatorWindow.lean` | perturbed spectrum in the closed `‖V‖` neighborhoods |
| 3–4, every vector | `Spectral/Stone/{Calculus,Relative}.lean` | Duhamel, strong continuity, global derivative |
| 5, score | `Proof/OperatorVelocity.lean` | scaled velocity and positive score in every Hilbert space |
| 6, cancellation | `Proof/OperatorBlindSpot.lean` | finite spectral phases and dominated convergence |
| 7, uniform angle | `Proof/OperatorGeometry.lean` | strict projection bound without norm attainment |
| Assembly | `Proof/OperatorMain.lean`, `OperatorWindow.lean` | complementary projections, window equality, cross gaps |
| Operator sharpness | `Proof/Operator{Bounded,Matrix}.lean`, `Spectral/PVM/Eigenvector.lean` | matrix/operator bridge |

The window proof uses real `infDist` and nearest points of nonempty closed sets.
Scalar support makes the two component projections complementary and identifies the open `d/2` window.
The cross gaps are `d-‖V‖>‖V‖`. The checked conditional score argument then supplies the strict bound.
The sharpness bridge preserves self-adjointness, the real resolvent spectrum, every Borel projection
and the operator norm. It invokes the original matrix example, whose midpoint is outside the open window.

## Pitfalls and evidence

- Public exposed definitions need public data helpers; use typed tactic terms for private proof arguments.
- Import the bounded-operator C-star instance explicitly; phase-formula transport is algebraic.
- Finite nearest-point phase representatives stay in their sets; convergence is needed only almost everywhere.
- Keep closed perturbation neighborhoods and the open half-gap window distinct at their endpoints.
- Shared helper logs can collide; task-local capture records the actual command (`notes/README.md`).
- Proof evidence: `notes/verification-2.md`; enabled Comparator/NanoDa and paper records: `notes/verification-3.md`.
- Local kernel/Comparator checks do not constitute Linux Palomar preflight or catalog promotion.
