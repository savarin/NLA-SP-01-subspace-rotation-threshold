/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Positive score (paper, Lemma 2.3)

If `f` starts at `1`, stays in `[-1, 1]` and obeys the speed limit with `c ≤ 1`, then the score
`∫ K(t) f(t) dt` is at least `(1 - c²) κ`, where `κ = ½ ∫ (sin t / t)² dt` (which equals `π / 2`;
the proof of the theorem only needs `κ > 0`).

The proof integrates by parts on `|t| ≥ ε` and lets `ε → 0`; the extra boundary terms
`2/ε - (f(ε) + f(-ε)) sin ε / ε²` tend to zero because `1 - f(t) ≤ c² t² / 2`.
-/

@[expose] public section

namespace Proof

open MeasureTheory

/-- **Positive score.** -/
theorem score_lower_bound {f f' : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hbound : ∀ t, |f t| ≤ 1)
    (hspeed : ∀ t, |f' t| ≤ c * Real.sqrt (1 - f t ^ 2))
    (hnear : ∀ t, 1 - f t ≤ c ^ 2 * t ^ 2 / 2) :
    (1 - c ^ 2) * ((∫ t, (Real.sin t / t) ^ 2) / 2) ≤ ∫ t, kernel t * f t := by
  sorry

/-- The constant of the score is positive. -/
theorem sinc_sq_integral_pos : 0 < ∫ t, (Real.sin t / t) ^ 2 := by
  sorry

end Proof
