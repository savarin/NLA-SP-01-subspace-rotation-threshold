# NLA-SP-01: The sharp generic threshold for spectral-subspace rotation

Let A be a self-adjoint operator, possibly unbounded, on a complex Hilbert space, whose spectrum splits into two
nonempty closed parts at distance at least d > 0, and let V be a bounded self-adjoint operator with ‖V‖ < d/2.
Then the spectral subspace of each part turns by less than a right angle: the spectral projection P of A for the
part and the spectral projection Q of A + V for the points within d/2 of it satisfy ‖P − Q‖ < 1. The constant 1/2
is sharp: for A = diag(0, d) and V = diag(d/2, −d/2), both eigenvalues meet at the midpoint d/2 and ‖P − Q‖ = 1.
This answers problem SP-01 of OpenProblemsInNLA, a question of Kostrykin, Makarov and Motovilov; Seelmann's earlier
general bound was 0.4548.

## Status

| Part | State |
|---|---|
| Paper | final, 12 pages (`paper/preprint.tex`, SHA-256 `b0a429f5…`). No human review. AI checks only; the last read `6a873d67…`, and reviews/ lists every change since: [reviews/](reviews/README.md) |
| Lean statement, `lean/Challenge.lean` | four theorems; imports only Mathlib; the boundary check passes |
| Lean proof | proved, using only the three standard axioms; [BLUEPRINT.md](BLUEPRINT.md) maps each paper step |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2.1, Small moves | `lean/Proof/SmallMoves.lean` | proved |
| Lemma 2.2, Speed limit | `lean/Proof/SpeedLimit.lean` | proved |
| Lemma 2.3, Positive score | `lean/Proof/Score.lean`, `lean/Proof/Kernel.lean` | proved |
| Lemma 2.4, Blind spot | `lean/Proof/BlindSpot.lean`, `lean/Proof/Kernel.lean` | proved |
| Section 3, Steps 1–2, The common domain and the inverse | `lean/Proof/OperatorPerturbation.lean`, `lean/Proof/OperatorResolvent.lean`, `lean/Proof/OperatorInverse.lean` | proved |
| Lemma 3.1, Velocity (Steps 3–4) | `lean/Spectral/Stone/Calculus.lean`, `lean/Spectral/Stone/Relative.lean` | proved |
| Section 3, Step 5, The scalar score | `lean/Proof/OperatorVelocity.lean` | proved |
| Section 3, Step 6, Spectral pieces for eigenvectors | `lean/Proof/OperatorBlindSpot.lean` | proved |
| Section 3, Step 7, The uniform angle bound | `lean/Proof/OperatorGeometry.lean` | proved |
| Theorem 1.2 | `lean/Solution.lean`, from `lean/Proof/Main.lean`, `lean/Proof/OperatorMain.lean` and the example in `lean/Proof/Sharpness.lean` | proved |

Supporting facts have files of their own, listed in [BLUEPRINT.md](BLUEPRINT.md).

## Main results

Stated in [lean/Challenge.lean](lean/Challenge.lean), namespace `NLA.SP01`; one line for each theorem Comparator checks.

- `operator_half_gap_threshold`: on any complex Hilbert space, separable or not, for a self-adjoint, possibly
  unbounded `A`, a bounded self-adjoint `V`, a split of the spectrum into closed nonempty `σ ∪ τ` with every gap
  at least `d > 0`, and `‖V‖ < d/2`: both spectral measures exist, and every representing pair has `‖P − Q‖ < 1`.
- `operator_half_gap_threshold_sharp`: for every `d > 0`, an example on `ℂ²` with `‖V‖ = d/2` and `‖P − Q‖ = 1`.
- `half_gap_threshold`: the first, for Hermitian matrices of every size.
- `half_gap_threshold_sharp`: the second, for Hermitian matrices.

## How to check it

`lean/Challenge.lean` is the only file to trust: 93 lines of Lean code (160 with comments) that define spectral
projections, bounded perturbations, the operator spectrum and projection-valued measures, and state the four
theorems. Everything else is checked by machine:

    lake exe cache get && lake build         # about 30 s for the project after the cache
    uv run scripts/check_boundary.py         # the four targets, imports and axioms
    bash scripts/run_comparator.sh           # Comparator with NanoDa; Linux, or LOCAL=1 on macOS
    bash scripts/negative_control.sh         # must reject ‖V‖ < d in place of ‖V‖ < d/2 in the matrix theorem

Further checks, each described in its README: [scripts/checks/](scripts/checks/README.md).

## Verification

Each check on record, with its revision and date; full records in [verification/](verification/).

| Revision | Toolchain | Build | Boundary check | Comparator | Negative control | Date |
|---|---|---|---|---|---|---|
| e005fa4 | v4.37.0-rc1 | 6,617 jobs, 32 s; peak 4.3 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 96 s; peak 3.5 GiB | baseline accepted; ‖V‖ < d rejected, 140 s | 2026-12-16 |
| cc08c51 | v4.37.0-rc1 | 6,617 jobs, 32 s; peak 4.4 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 94 s; peak 3.5 GiB | baseline accepted; ‖V‖ < d rejected, 144 s | 2026-12-19 |
| 16dd832 | v4.37.0-rc1 | 6,617 jobs, 44 s; peak 4.2 GiB | passed; only the three standard axioms | Lean kernel and NanoDa: passed, 101 s; peak 3.5 GiB | baseline accepted; ‖V‖ < d rejected, 165 s | 2026-12-24 |

No Lean source, Lake file, toolchain, Comparator configuration or check script has changed since 16dd832, so its runs
cover every later commit.

## Novelty and audience

Before this proof the catalog listed SP-01 as partially resolved; it now lists it as Lean verified (pull request
#448). The threshold was known for rank-two perturbations. GPT 6.3 Astra constructs the proof. Claude Opus 5.5 and
GPT 6.1 Sol formalize it in Lean. The author directs the research, verification and exposition. The proof has not
been examined in depth by human experts; the novelty of its ideas has not been established. It has been checked by
AI agents; see [reviews/](reviews/README.md). The paper is for readers who know the spectral theorem and the
Fourier transform.

## License

Apache-2.0; see [LICENSE](LICENSE). `lean/Spectral.lean` and `lean/Spectral/` port the spectral and Stone library
`savarin/lean-spectral-theory` (d19e279), Apache-2.0, with copyright and author notices retained; per-file hashes:
[support/spectral-port.md](support/spectral-port.md).
