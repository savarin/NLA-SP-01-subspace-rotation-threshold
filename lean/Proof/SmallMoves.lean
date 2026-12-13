/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs

/-!
# Small moves (paper, Lemma 2.1)

Every eigenvalue of `A + V` lies within `‖V‖` of an eigenvalue of `A`.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- **Small moves.** Every eigenvalue of `A + V` lies within `‖V‖` of an eigenvalue of `A`. -/
theorem small_moves (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    (i : Fin n) : ∃ j, |(hA.add hV).eigenvalues i - hA.eigenvalues j| ≤ ‖V‖ := by
  sorry

end Proof
