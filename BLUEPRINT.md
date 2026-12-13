# Blueprint

The plan for the Lean proof, written before the proof. Each paper lemma maps to one Lean file.

## Target

`NLA.SP01.half_gap_threshold` in `lean/Challenge.lean`: for Hermitian matrices `A` and `V`, if
the eigenvalues of `A` split into nonempty sets σ and τ with every pair at least d > 0 apart, and
‖V‖ < d/2 in the operator norm, then ‖E_A(σ) − E_{A+V}(O_{d/2}(σ))‖ < 1. Source: OpenProblemsInNLA,
SP-01, in its finite-dimensional setting. The paper, `paper/paper.tex`, proves it for every
self-adjoint operator.

## Proof route

Fix a unit vector x in the range of P. Set v = ‖V‖, a = d − v, c = v / a < 1,
U(t) = exp(−itA/a) exp(itB/a), f(t) = Re ⟪x, U(t) x⟫.

**Small moves (Lemma 2.1).** Every eigenvalue of B = A + V is within v of an eigenvalue of A. So
Q projects onto the eigenvalues of B near σ, I − Q onto those near τ, and each is at least a away
from the other part of A's spectrum.

**Speed limit (Lemma 2.2).** U(t) x stays on the unit sphere with speed at most c, so
|f'| ≤ c √(1 − f²) and 1 − f(t) ≤ c² t² / 2. Stated in Lean for any such curve.

**Positive score (Lemma 2.3).** For the kernel K(t) = 2 (sin t − t cos t) / t³,
∫ K f ≥ (1 − c²) κ with κ = ½ ∫ (sin t / t)². Integration by parts on |t| ≥ ε, then ε → 0.

**Blind spot (Lemma 2.4).** ∫ K(t) e^{itξ} dt = 0 for |ξ| ≥ 1, by Fourier inversion. With
eigenvector expansions, the part of x outside the range of Q adds nothing to the score.

**Theorem (Main).** The score is at least (1 − c²) κ and at most ∫ |K| · ‖Q x‖, so ‖Q x‖ ≥ γ > 0;
the same with σ and τ swapped; then ‖P − Q‖ ≤ √(1 − γ²) < 1.

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Lemma 2.1, Small moves | `lean/Proof/SmallMoves.lean` | `Proof.small_moves` | open |
| Lemma 2.2, Speed limit | `lean/Proof/SpeedLimit.lean` | `Proof.speed_limit` | open |
| Lemma 2.3, Positive score | `lean/Proof/Score.lean` | `Proof.score_lower_bound`, `Proof.sinc_sq_integral_pos` | open |
| Lemma 2.4, Blind spot | `lean/Proof/BlindSpot.lean` | `Proof.kernel_fourier_eq_zero` | open |
| Theorem 1.2 | `lean/Proof/Main.lean` | `Proof.half_gap_threshold` | open |
| The statement | `lean/Challenge.lean`, restated in `lean/Solution.lean` | `NLA.SP01.half_gap_threshold` | reduced to Main |

## Pitfalls

- `Σ` is Lean syntax, so the paper's Σ is `τ` in Lean.
- The score needs only κ > 0, not κ = π/2: Lean avoids evaluating ∫ (sin t / t)².
- Mathlib's Fourier transform uses e^{−2πi t ξ}; Lemma 2.4 needs a rescaling to apply its
  inversion theorem.
- In Lean `t / 0 = 0`, so `(sin t / t)²` is 0 at t = 0; the integral is unaffected.
- `scripts/check_boundary.py` counts the hole keyword in comments too; the Challenge's docstring
  avoids the word.

## Code mapping

    lean/Challenge.lean           the statement, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► Proof/Main ──► SmallMoves · SpeedLimit · Score · BlindSpot ──► Proof/Defs
