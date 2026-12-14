# Blueprint

The plan for the Lean proof, written before the proof. Each paper lemma maps to one Lean file.

## Target

`NLA.SP01.half_gap_threshold` in `lean/Challenge.lean`: for Hermitian matrices `A` and `V`, if
the eigenvalues of `A` split into nonempty sets σ and τ with every pair at least d > 0 apart, and
‖V‖ < d/2 in the operator norm, then ‖E_A(σ) − E_{A+V}(O_{d/2}(σ))‖ < 1. Source: OpenProblemsInNLA,
SP-01, in its finite-dimensional setting. The paper, `paper/paper.tex`, proves it for every
self-adjoint operator.

`NLA.SP01.half_gap_threshold_sharp` addresses equality. In Example 1.3, A has eigenvalues 0 and d.
The perturbation moves both to d/2. The open window misses the midpoint, so Q = 0, while P
has norm one.

## Proof route

Fix a unit vector x in the range of P. Set v = ‖V‖, a = d − v, c = v / a < 1,
U(t) = exp(−itA/a) exp(itB/a), f(t) = Re ⟪x, U(t) x⟫.

**Small moves (Lemma 2.1).** Every eigenvalue of B = A + V is within v of an eigenvalue of A. So
Q projects onto the eigenvalues of B near σ, I − Q onto those near τ, and each is at least a away
from the other part of A's spectrum.

**Speed limit (Lemma 2.2).** U(t) x stays on the unit sphere with speed at most c, so
|f'| ≤ c √(1 − f²) and 1 − f(t) ≤ c² t² / 2. Stated in Lean for any such curve.

**Positive score (Lemma 2.3).** For the kernel K(t) = 2 (sin t − t cos t) / t³,
∫ K f ≥ (1 − c²) κ with κ = ½ ∫ (sin t / t)². Lean avoids the paper's ε-limit: the difference of
the two integrands is the derivative of G(t) = f(t) sin t / t² − 1/t, which extends continuously
to G(0) = 0, so the fundamental theorem of calculus on [−R, 0] and [0, R] gives the identity.

**Blind spot (Lemma 2.4).** ∫ K(t) e^{itξ} dt = 0 for |ξ| ≥ 1, by Fourier inversion. With
eigenvector expansions, the part of x outside the range of Q adds nothing to the score.

**Theorem (Main).** The score is at least (1 − c²) κ and at most ∫ |K| · ‖Q x‖, so ‖Q x‖ ≥ γ > 0;
the same with σ and τ swapped; then ‖P − Q‖ ≤ √(1 − γ²) < 1.

## Key lemmas

| Paper | Lean file | Declaration | Status |
|---|---|---|---|
| Lemma 2.1, Small moves | `lean/Proof/SmallMoves.lean` | `Proof.small_moves` | proved |
| Lemma 2.2, Speed limit | `lean/Proof/SpeedLimit.lean` | `Proof.speed_limit` | proved |
| Lemma 2.3, Positive score | `lean/Proof/Score.lean` | `Proof.score_lower_bound`, `Proof.sinc_sq_integral_pos` | proved |
| Lemma 2.4, Blind spot | `lean/Proof/BlindSpot.lean` | `Proof.kernel_fourier_eq_zero` | proved |
| Kernel facts (support) | `lean/Proof/Kernel.lean` | `Proof.kernel_eq`, `Proof.integrable_kernel` | proved |
| Theorem 1.2 | `lean/Proof/Main.lean` | `Proof.half_gap_threshold` (via `score_drift`, `integral_kernel_drift_eq_zero`, `visible_bound`, `half_gap_aux`) | proved |
| Strict threshold | `lean/Challenge.lean`, restated in `lean/Solution.lean` | `NLA.SP01.half_gap_threshold` | proved |
| Example 1.3, sharpness | `lean/Proof/Sharpness.lean` | `Proof.half_gap_threshold_sharp` → `NLA.SP01.half_gap_threshold_sharp` | proved; verified with the threshold (README, Verification) |

## Pitfalls

- Skip `NormedSpace.exp`: write e^{isM} in M's eigenbasis, so the blind spot becomes a finite double sum and the
  derivative can be checked coefficient by coefficient.
- `spectralProjection`'s `if` uses classical decidability; state lemmas about it under `open scoped Classical in`.
- Names at this Mathlib: `integrable_finsetSum`, `integral_finsetSum`; for `fun t => ∑ …` use
  `HasDerivAt.fun_sum`; `if_pos`/`if_neg` are deprecated, so write `simp only [h, ↓reduceIte]`.
- `∫ t, f t + ∫ t, g t` parses as one integral of a sum; write `(∫ t, f t) + ∫ t, g t`.
- `set e := hA.eigenvectorBasis` stops `simp_rw` with lemmas stated for `hA.eigenvectorBasis`; don't `set` bases.
- `Σ` is Lean syntax, so the paper's Σ is `τ` in Lean.
- `kernel` is defined as ½ ∫₋₁¹ (1 − s²) cos(t s) ds; the paper's closed form is `Proof.kernel_eq`.
  This makes continuity and the Fourier link immediate.
- A complex inner-product space has no global real inner product; work with `Re ⟪·,·⟫_ℂ`, and
  bridge `RCLike.re` to `Complex.re` with `RCLike.re_to_complex`.
- The score needs only κ > 0, not κ = π/2: Lean avoids evaluating ∫ (sin t / t)².
- Mathlib's Fourier transform uses e^{−2πi t ξ}; Lemma 2.4 needs a rescaling to apply its
  inversion theorem.
- In Lean `t / 0 = 0`, so `(sin t / t)²` is 0 at t = 0; the integral is unaffected.
- Compute the real spectrum of a complex diagonal matrix via `spectrum.algebraMap_mem_iff`
  and `spectrum_diagonal`. This avoids any choice of eigenvalue order.

## Code mapping

    lean/Challenge.lean           both statements, Mathlib only
            │ restated word for word by
    lean/Solution.lean ──► Proof/Main ──► SmallMoves · SpeedLimit · Score · BlindSpot ──► Proof/Defs
                       └─► Proof/Sharpness ──► Proof/Defs
