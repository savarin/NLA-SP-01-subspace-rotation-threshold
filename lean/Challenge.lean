/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The half-gap threshold for spectral-subspace rotation (Challenge)

OpenProblemsInNLA, SP-01, in its finite-dimensional setting. Let `A` be a Hermitian matrix whose
eigenvalues split into two nonempty sets `σ` and `τ` at distance at least `d > 0`, and let `V` be
Hermitian with operator norm below half of `d`. Let `P` project onto the eigenvectors of `A` with
eigenvalues in `σ`, and `Q` onto the eigenvectors of `A + V` with eigenvalues closer than half of
`d` to `σ`. Then `‖P - Q‖ < 1`: no vector of either range is perpendicular to the other range.

Norms are operator norms (`Matrix.Norms.L2Operator`). This is the only Lean file a reader has to
trust. It imports only Mathlib, defines inline every term it uses, and leaves one proof hole
for each of the two theorems listed in `comparator.json`.
-/

@[expose] public section

namespace NLA.SP01

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

open scoped Classical in
/-- The spectral projection `E_A(S)` of a Hermitian matrix `A` onto its eigenvalues in `S`:
`U diag(1_S(λ_i)) U*`, where `A = U diag(λ_i) U*` is Mathlib's spectral decomposition. -/
noncomputable def spectralProjection (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i => if hA.eigenvalues i ∈ S then (1 : ℂ) else 0) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- `O_r(S)`: the real numbers closer than `r` to some point of `S`. -/
def openNeighborhood (S : Set ℝ) (r : ℝ) : Set ℝ :=
  {x | ∃ s ∈ S, |x - s| < r}

/-- **SP-01 for Hermitian matrices.** If the eigenvalues of `A` split into nonempty sets `σ`
and `τ` at distance at least `d > 0`, and the Hermitian perturbation `V` has norm below half of
`d`, then the spectral projections `P = E_A(σ)` and `Q = E_{A+V}(O_{d/2}(σ))` satisfy
`‖P - Q‖ < 1`. -/
theorem half_gap_threshold (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (σ τ : Set ℝ) (hσ : σ.Nonempty) (hτ : τ.Nonempty)
    (hspec : Set.range hA.eigenvalues = σ ∪ τ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) (hV_lt : ‖V‖ < d / 2) :
    ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ < 1 := by
  sorry

/-- **The threshold is sharp.** For every `d > 0` there are 2 × 2 Hermitian matrices meeting every
hypothesis of `half_gap_threshold` except that `‖V‖ = d / 2`, for which `‖P - Q‖ = 1`. -/
theorem half_gap_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (A V : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian) (σ τ : Set ℝ),
      σ.Nonempty ∧ τ.Nonempty ∧ Set.range hA.eigenvalues = σ ∪ τ ∧
      (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) ∧ ‖V‖ = d / 2 ∧
      ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ = 1 := by
  sorry

end NLA.SP01
