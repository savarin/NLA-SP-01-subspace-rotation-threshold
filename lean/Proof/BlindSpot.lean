/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Blind spot (paper, Lemma 2.4)

`K(t) = ½ ∫_{-1}^{1} (1 - s²) e^{its} ds`, so by Fourier inversion `∫ K(t) e^{itξ} dt` is
`π (1 - ξ²)` for `|ξ| ≤ 1` and zero for `|ξ| ≥ 1`, endpoints included. The score therefore cannot
see a pair of eigenvalues, one of `A` and one of `A + V`, that are at least `a` apart.
-/

@[expose] public section

namespace Proof

open MeasureTheory

/-- **Blind spot.** The kernel's Fourier transform vanishes at every `|ξ| ≥ 1`. -/
theorem kernel_fourier_eq_zero {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    ∫ t, (kernel t : ℂ) * Complex.exp (t * ξ * Complex.I) = 0 := by
  sorry

end Proof
