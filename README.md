# The sharp half-gap threshold for spectral-subspace rotation

Let A be a self-adjoint operator, possibly unbounded, on a complex Hilbert space, whose spectrum splits into two
nonempty closed parts at distance at least d > 0, and let V be a bounded self-adjoint operator with ‖V‖ < d/2.
Then the spectral subspace of each part turns by less than a right angle: the spectral projection P of A for the
part and the spectral projection Q of A + V for the points within d/2 of it satisfy ‖P − Q‖ < 1. The constant 1/2
is sharp: for A = diag(0, d) and V = diag(d/2, −d/2), both eigenvalues meet at the midpoint d/2 and ‖P − Q‖ = 1.
This answers a question of Kostrykin, Makarov and Motovilov; the best earlier constant was 0.4548.

## Status

| Part | State |
|---|---|
| Paper | final, 12 pages (`paper/paper.tex`, SHA-256 `91dff8fe…`); AI audits only: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | four theorems; imports only Mathlib; the boundary check passes |
| Lean proof | proved with only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |
| Checks (macOS, 2026-12-14) | 3013a78: build, NanoDa replay, negative control; 79756e2: Comparator, both kernels |

No Lean file has changed since 3013a78. Details: [notes/verification-2.md](notes/verification-2.md),
[notes/verification-3.md](notes/verification-3.md).

## Main results (namespace `NLA.SP01`)

- `operator_half_gap_threshold`: on any complex Hilbert space, separable or not, for a self-adjoint, possibly
  unbounded `A`, a bounded self-adjoint `V`, a split of the spectrum into closed nonempty `σ ∪ τ` with every gap
  at least `d > 0`, and `‖V‖ < d/2`: both spectral measures exist, and every representing pair has `‖P − Q‖ < 1`.
- `operator_half_gap_threshold_sharp`: for every `d > 0`, an example on `ℂ²` with `‖V‖ = d/2` and `‖P − Q‖ = 1`.
- `half_gap_threshold`, `half_gap_threshold_sharp`: the Hermitian-matrix versions, unchanged from `b62de3b`.

## How to check it

`lean/Challenge.lean` is the only file to trust; everything else is checked by machine:

    lake exe cache get && lake build
    python3 scripts/check_boundary.py comparator.json   # four targets, imports and axioms
    bash scripts/run_comparator.sh                       # Comparator with NanoDa; Linux, or LOCAL=1
    python3 scripts/operator_negative_control.py check   # must reject ‖V‖ < d, and ∃ for ∀

## Novelty and audience

Before this proof the catalog listed SP-01 as partially resolved: the threshold was known for rank-two perturbations.
GPT 6.3 Astra constructs the proof. Claude Opus 5.5 and GPT 6.1 Sol formalize it in Lean. The author directs the
research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of
its ideas has not been established. It has been checked by AI agents; see [reviews/](reviews/README.md).
`lean/Spectral/` ports the spectral and Stone library `savarin/lean-spectral-theory` (d19e279), Apache-2.0.

## License

Apache-2.0; see [LICENSE](LICENSE).
