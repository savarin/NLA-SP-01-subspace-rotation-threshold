# NLA-SP-01: the half-gap threshold for spectral-subspace rotation

Problem SP-01 of OpenProblemsInNLA asks: if the spectrum of a self-adjoint operator splits into two
closed pieces at distance d, does every self-adjoint perturbation of norm below d/2 keep the
spectral subspace of each piece less than a right angle away from where it was? This repository
answers yes, and holds the answer twice:

    paper/   the proof for people: paper/paper.pdf, 12 pages, for every self-adjoint operator
    lean/    the proof for Lean: Hermitian matrices, the problem's finite-dimensional setting

The two halves share names. Each lemma in the paper is proved in a Lean file of the same name:
Lemma 2.2, "Speed limit", lives in `lean/Proof/SpeedLimit.lean`. `BLUEPRINT.md` lists every pair.

## Status

| Part | State |
|---|---|
| Paper | final (`paper/paper.tex`, SHA-256 `c294f12a…`), the unbounded case in full. An AI mathematics check read the merged revision (`b300f35c…`) line by line; two AI reader tests read the round-two revision (`6a873d67…`), whose text the final paper keeps, and found no step to reconstruct; the AI referee read the first draft. Which revision each audit read: [reviews/README.md](reviews/README.md). No human review |
| Lean statement, `lean/Challenge.lean` | two theorems: the threshold and its sharpness; the full boundary check passes |
| Lean threshold | Lemmas 2.1–2.4 and the strict bound proved for Hermitian matrices using only the three standard axioms |
| Lean sharpness | proved for every d > 0: at ‖V‖ = d/2 the conclusion fails, ‖P − Q‖ = 1; only the three standard axioms |

| Paper | Lean file | Proof |
|---|---|---|
| Lemma 2.1, Small moves | `lean/Proof/SmallMoves.lean` | proved |
| Lemma 2.2, Speed limit | `lean/Proof/SpeedLimit.lean` | proved |
| Lemma 2.3, Positive score | `lean/Proof/Score.lean` | proved |
| Lemma 2.4, Blind spot | `lean/Proof/BlindSpot.lean` | proved (the Fourier statement; its matrix form is part of `Main`) |
| Facts about the kernel | `lean/Proof/Kernel.lean` | proved |
| Theorem 1.2 | `lean/Proof/Main.lean` | proved |
| Example 1.3, sharpness | `lean/Proof/Sharpness.lean` | proved |

## Main results

- `NLA.SP01.half_gap_threshold`, stated in [lean/Challenge.lean](lean/Challenge.lean): let `A` be
  a Hermitian matrix whose eigenvalues split into nonempty sets σ and τ at distance at least
  d > 0, and `V` Hermitian with ‖V‖ < d/2. Let P project onto the eigenvectors of `A` with
  eigenvalues in σ, and Q onto those of `A + V` with eigenvalues closer than d/2 to σ. Then
  ‖P − Q‖ < 1.
- `NLA.SP01.half_gap_threshold_sharp` gives a two-dimensional example for every d > 0
  with ‖V‖ = d/2 and ‖P − Q‖ = 1.

Both theorems are verified; see [Verification](#verification).

The paper proves the same for every self-adjoint operator, bounded or not, and shows the constant
1/2 cannot be improved: `A = diag(0, d)` and `V = diag(d/2, −d/2)` give ‖P − Q‖ = 1.

## What is here

The tree of the `math` template, filled in for SP-01:

    paper/paper.tex        the paper; paper.pdf is built from it
    paper/figures/         interlace.tex (the spectrum), score.tex (the proof in one picture)
    lean/Challenge.lean    the two statements, each with one proof hole
    lean/Solution.lean     the same two statements, with proofs from the library
    lean/Proof/            Defs, Kernel, SmallMoves, SpeedLimit, Score, BlindSpot, Main, Sharpness
    comparator.json        checks both main results with the three standard axioms
    scripts/               the boundary check, the negative control and Comparator
    reviews/               audits of the paper: who, what and which revision
    scripts/kernel_l1_norm.py  reproduces the paper's one computed number, ‖K‖₁ ≈ 3.872

## Trust boundary

`lean/Challenge.lean` is the only Lean file a reader has to trust: it imports only Mathlib,
defines inline the two terms it uses (`spectralProjection`, `openNeighborhood`) and leaves one
proof hole per theorem. `lean/Solution.lean` repeats both statements word for word and supplies
the proofs from `lean/Proof/`. The only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

## Build and verify

    lake exe cache get
    lake build
    python3 scripts/check_boundary.py --challenge-only   # while proofs are open
    python3 scripts/check_boundary.py                    # once they are closed
    bash scripts/negative_control.sh                     # requires ‖V‖ < d to be rejected
    cd paper && latexmk -pdf paper.tex

## Verification

The first two rows predate the sharpness statement; the later rows cover both theorems. No Lean source, Lake file,
toolchain, Comparator configuration or script has changed since 4cf05e7, so the runs from 4cf05e7 on also cover
the Lean of every later commit. The last two rows are Palomar's mechanical verification of the commits submitted
to it.

| Revision | Toolchain | Build | Boundary check | Negative control | Date |
|---|---|---|---|---|---|
| before the first SP-01 commit | v4.37.0-rc1 | 5,903 jobs, 4.9 s | statement only: passed | not yet (proofs open) | 2026-12-12 |
| working tree on ff6d63f, uncommitted | v4.37.0-rc1 | 6,213 jobs | full: passed; axioms `Classical.choice`, `Quot.sound`, `propext` | `‖V‖ < d` rejected (LOCAL=1, no sandbox) | 2026-12-13 |
| 4cf05e7 (Lean as committed: threshold and sharpness) | v4.37.0-rc1 | 6,215 jobs, 15.7 s, own modules rebuilt | full: passed for both theorems; axioms `Classical.choice`, `Quot.sound`, `propext` | `‖V‖ < d` rejected (LOCAL=1, no sandbox) | 2026-12-13 |
| ee1e45d (first Palomar submission; historical) | v4.37.0-rc1 | Palomar's fresh build | Comparator (Lean kernel and NanoDa) and con-ron: both theorems accepted | not part of Palomar's run | 2026-12-13 |
| 03c5ba7 (second Palomar submission, run 49212534604) | v4.37.0-rc1 | Palomar's fresh build | mechanical verification passed for both theorems | not part of Palomar's run | 2026-12-14 UTC |

## Novelty and audience

The best constant for this question in print is 0.4548 (Seelmann, 2018); the catalog lists the
problem as open. GPT 6.3 Astra constructs the proof. Claude Opus 5.5 formalizes it in Lean. The author directs the research, verification and exposition. The proof has not been examined in depth by human experts; the novelty of its ideas has not been established. It has been checked by AI agents; see [reviews/](reviews/README.md).
The paper is for readers who know the spectral theorem and the Fourier transform.

## Template

Made from the `math` template. Fixes to the template arrive with `git pull template main`.

## License

Apache-2.0; see [LICENSE](LICENSE).
