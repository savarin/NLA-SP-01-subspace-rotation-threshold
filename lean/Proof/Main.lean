/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SmallMoves
public import Proof.SpeedLimit
public import Proof.Score
public import Proof.BlindSpot

/-!
# The theorem (paper, proof of Theorem 1.2)

Take a unit vector `x` in the range of `P` and compute its score in two ways. Speed limit and
positive score give a lower bound `(1 - c²) κ` with `c = ‖V‖ / (d - ‖V‖) < 1`. Small moves and the
blind spot show the part of `x` outside the range of `Q` contributes nothing, so the score is at
most `∫ |K| · ‖Q x‖`. Hence `‖Q x‖ ≥ γ > 0`, likewise with `σ` and `τ` swapped, and
`‖P - Q‖ ≤ √(1 - γ²) < 1`.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- **The half-gap theorem for Hermitian matrices.** -/
theorem half_gap_threshold (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (σ τ : Set ℝ) (hσ : σ.Nonempty) (hτ : τ.Nonempty)
    (hspec : Set.range hA.eigenvalues = σ ∪ τ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) (hV_lt : ‖V‖ < d / 2) :
    ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ < 1 := by
  sorry

end Proof
