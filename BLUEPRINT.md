# Blueprint

## Targets

The two selected matrix theorems remain `NLA.SP01.half_gap_threshold` and
`NLA.SP01.half_gap_threshold_sharp`; their statements and proofs are unchanged.
The full operator target is recorded as `NLA.SP01.operatorHalfGapStatement` in the
Mathlib-only `lean/Challenge.lean`. It is a complete proposition, **not a proved theorem**.
`notes/operator-statement.md` compares every definition with the catalog before operator proofs.

## Matrix proof (existing, verified)

| Paper | File under `lean/Proof/` | Principal declaration |
| --- | --- | --- |
| Small moves | `SmallMoves.lean` | `small_moves` |
| Speed limit | `SpeedLimit.lean` | `speed_limit` |
| Positive score | `Score.lean` | `score_lower_bound`, `sinc_sq_integral_pos` |
| Blind spot | `BlindSpot.lean` | `kernel_fourier_eq_zero` |
| Kernel facts | `Kernel.lean` | `kernel_eq`, `integrable_kernel` |
| Threshold and sharpness | `Main.lean`, `Sharpness.lean` | `half_gap_threshold`, `half_gap_threshold_sharp` |

## Operator extension (block 1)

All rows below have Lean proofs; independent statement review is still pending.
Checks and exact declaration names: `notes/operator-proof-map.md`, `notes/operator-roots.json`.

| Step | File | Scope |
| --- | --- | --- |
| Spectral/Stone foundation | `lean/Spectral/` | port from d19e279; both capstones on current pins |
| 1, common domain | `lean/Proof/OperatorPerturbation.lean` | self-adjoint bounded perturbation; both PVMs exist |
| 3–4, every vector | `Spectral/Stone/Calculus.lean`, `Relative.lean` | Duhamel, strong continuity, global derivative |
| 5, positive score | `lean/Proof/OperatorVelocity.lean` | time-scaled velocity and score, any Hilbert space |
| 6, cancellation | `lean/Proof/OperatorBlindSpot.lean` | finite spectral phases and dominated convergence |
| 7, uniform angle | `lean/Proof/OperatorGeometry.lean` | projection norm bound without norm attainment |
| Assembly | `lean/Proof/OperatorMain.lean` | strict bound conditional on cross-separated components |
| 2, resolvents | `lean/Proof/OperatorResolvent.lean`, `OperatorSupport.lean`, `OperatorInverse.lean` | quantitative inverse; scalar support; perturbed spectrum approximation |

Remaining: turn the proved spectral approximation into two closed neighborhoods; identify their
complementary projections and the open window, prove the cross gaps, and discharge the component
premises. Exact next obligations: `notes/operator-obligations.md`. No operator threshold theorem or
new Challenge hole was added. The matrix sharpness-to-operator bridge also remains to be recorded.

## Pitfalls and evidence

- Public exposed definitions cannot reference private data helpers; proof arguments need typed tactic terms.
- Import the bounded-operator C-star instance explicitly on this Mathlib pin.
- Equality of phase formulas is algebraic, not definitional; transport the whole integral operator.
- Finite nearest-point representatives stay in the spectral sets; convergence is needed only almost everywhere.
- Shared helper logs can collide; use task-local command capture (`notes/README.md`).
- Verification scope and resources: `notes/verification.md`; no full operator or Palomar-preflight claim.
