# NLA-SP-01: the half-gap threshold for spectral-subspace rotation

Problem SP-01 of OpenProblemsInNLA asks: if the spectrum of a self-adjoint operator splits into two
closed pieces at distance d, does every self-adjoint perturbation of norm below d/2 keep the
spectral subspace of each piece less than a right angle away from where it was? This repository
answers yes, and holds the answer twice:

    paper/   the proof for people: paper/paper.pdf, 5 pages, for every self-adjoint operator
    lean/    the proof for Lean: Hermitian matrices, the problem's finite-dimensional setting

The two halves share names. Each lemma in the paper is proved in a Lean file of the same name:
Lemma 2.2, "Speed limit", lives in `lean/Proof/SpeedLimit.lean`. `BLUEPRINT.md` lists every pair.

## Status

| Part | State |
|---|---|
| Paper | written; reviewed by an independent AI referee, no gap found, fixes applied (`reviews/`); no human review yet |
| Lean statement, `lean/Challenge.lean` | written; the statement-only boundary check passes |
| Lean proof | the skeleton compiles; six statements in five files are open |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2.1, Small moves | `lean/Proof/SmallMoves.lean` | open |
| Lemma 2.2, Speed limit | `lean/Proof/SpeedLimit.lean` | open |
| Lemma 2.3, Positive score | `lean/Proof/Score.lean` | open |
| Lemma 2.4, Blind spot | `lean/Proof/BlindSpot.lean` | open |
| Theorem 1.2 | `lean/Proof/Main.lean` | open |

## Main results

- `NLA.SP01.half_gap_threshold`, stated in [lean/Challenge.lean](lean/Challenge.lean): let `A` be
  a Hermitian matrix whose eigenvalues split into nonempty sets σ and τ at distance at least
  d > 0, and `V` Hermitian with ‖V‖ < d/2. Let P project onto the eigenvectors of `A` with
  eigenvalues in σ, and Q onto those of `A + V` with eigenvalues closer than d/2 to σ. Then
  ‖P − Q‖ < 1.

The paper proves the same for every self-adjoint operator, bounded or not, and shows the constant
1/2 cannot be improved: `A = diag(0, d)` and `V = diag(d/2, −d/2)` give ‖P − Q‖ = 1.

## What is here

The tree of the `math` template, filled in for SP-01:

    paper/paper.tex        the paper; paper.pdf is built from it
    paper/figures/         interlace.tex (the spectrum), score.tex (the proof in one picture)
    lean/Challenge.lean    the statement alone, with one proof hole
    lean/Solution.lean     the same statement, proved from the library
    lean/Proof/            Defs, SmallMoves, SpeedLimit, Score, BlindSpot, Main
    comparator.json        checks NLA.SP01.half_gap_threshold; the three standard axioms
    scripts/               the boundary check, the negative control and Comparator
    reviews/               independent audits of the paper
    scripts/kernel_l1_norm.py  reproduces the paper's one computed number, ‖K‖₁ ≈ 3.872

## Trust boundary

`lean/Challenge.lean` is the only Lean file a reader has to trust: it imports only Mathlib,
defines inline the two terms it uses (`spectralProjection`, `openNeighborhood`) and leaves one
proof hole. `lean/Solution.lean` repeats it word for word and proves it from `lean/Proof/`, using
only `propext`, `Quot.sound` and `Classical.choice`.

## Build and verify

    lake exe cache get
    lake build
    python3 scripts/check_boundary.py --challenge-only   # while proofs are open
    python3 scripts/check_boundary.py                    # once they are closed
    bash scripts/negative_control.sh                     # requires ‖V‖ < d to be rejected
    cd paper && latexmk -pdf paper.tex

## Verification

| Revision | Toolchain | Build | Boundary check | Negative control | Date |
|---|---|---|---|---|---|
| before the first SP-01 commit | v4.37.0-rc1 | 5,903 jobs, 4.9 s | statement only: passed | not yet (proofs open) | 2026-12-12 |

## Novelty and audience

The best constant for this question in print is 0.4548 (Seelmann, 2018); the catalog lists the
problem as open. The proof has not yet been examined by human experts, and its novelty has not
been established. The paper is for readers who know the spectral theorem and the Fourier
transform.

## Template

Made from the `math` template. Fixes to the template arrive with `git pull template main`.

## License

Apache-2.0; see [LICENSE](LICENSE).
