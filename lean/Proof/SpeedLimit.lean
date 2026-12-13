/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Speed limit (paper, Lemma 2.2)

A curve `w` on the unit sphere whose velocity is at most `c` turns away from a fixed unit vector
`x` slowly: `f t = Re ⟪x, w t⟫` satisfies `|f'| ≤ c √(1 - f²)`. In words, writing `f = cos θ`,
the angle `θ` between `x` and `w t` grows at speed at most `c`.
-/

@[expose] public section

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Speed limit.** -/
theorem speed_limit {w w' : ℝ → E} {x : E} {c : ℝ} (hx : ‖x‖ = 1) (hw : ∀ t, ‖w t‖ = 1)
    (hderiv : ∀ t, HasDerivAt w (w' t) t) (hspeed : ∀ t, ‖w' t‖ ≤ c) (t : ℝ) :
    HasDerivAt (fun s => (inner ℂ x (w s)).re) (inner ℂ x (w' t)).re t ∧
      |(inner ℂ x (w' t)).re| ≤ c * Real.sqrt (1 - (inner ℂ x (w t)).re ^ 2) := by
  sorry

end Proof
