/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions

The two definitions of the statement, repeated from `Challenge.lean`, and the kernel `K` of the
score (paper, Section 2).
-/

@[expose] public section

namespace Proof

open Matrix

variable {n : ℕ}

open scoped Classical in
/-- The spectral projection `E_A(S)`; the same definition as in `Challenge.lean`. -/
noncomputable def spectralProjection (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i => if hA.eigenvalues i ∈ S then (1 : ℂ) else 0) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- `O_r(S)`; the same definition as in `Challenge.lean`. -/
def openNeighborhood (S : Set ℝ) (r : ℝ) : Set ℝ :=
  {x | ∃ s ∈ S, |x - s| < r}

/-- The kernel `K(t) = ½ ∫_{-1}^{1} (1 - s²) cos(t s) ds`. For `t ≠ 0` it equals
`2 (sin t - t cos t) / t³` (`Proof.kernel_eq`), the paper's formula, and `K(0) = 2/3`. Defining it
as an integral makes it continuous and shows at once that it is a Fourier transform. -/
noncomputable def kernel (t : ℝ) : ℝ :=
  (1 / 2) * ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * Real.cos (t * s)

end Proof
