# Paper

*The half-gap theorem for spectral subspaces*

A preprint dated 15 December 2026, not peer reviewed: [preprint.pdf](preprint.pdf), 12 pages.
[BLUEPRINT.md](../BLUEPRINT.md) maps each step to its Lean file.

## Highlights

- **The question and answer.** Kostrykin, Makarov and Motovilov asked whether a bounded self-adjoint perturbation
  of norm below d/2, where d is the distance between two closed parts of a self-adjoint operator's spectrum, can
  turn a spectral subspace by a right angle. It cannot, also for unbounded operators, and 1/2 is optimal
  (Section 1).
- **The angle.** One integral, the score, is computed two ways: slow motion bounds it below, separation bounds it
  above, and the lower bound is positive exactly when the perturbation's norm is below d/2 (Section 1).
- **Left open.** Section 4 asks for the sharp bound on the distance ‖P − Q‖ between the old and new spectral
  projections as a function of ‖V‖/d; the score argument's bound does not tend to zero with ‖V‖ (Section 2).

## Contents

- **1** The question
- **2** The proof
- **3** Unbounded operators
- **4** Open questions
- AI disclosure

## Files

| File | What it is |
|---|---|
| [preprint.pdf](preprint.pdf) | the paper, 12 pages |
| [preprint.tex](preprint.tex) | its source, SHA-256 `b0a429f5…` |
| [refs.bib](refs.bib) | the references |
| [style.sty](style.sty) | the style shared by papers made from the template |
| [figures/](figures/README.md) | the figures' sources, each described there |

Build the PDF here with `latexmk -pdf preprint.tex`.

## Checks

Who checked this paper, what each audit read, and what changed since: [reviews/](../reviews/README.md).
