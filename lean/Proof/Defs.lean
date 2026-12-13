/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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

/-- The kernel `K(t) = 2 (sin t - t cos t) / t³`, with its limit `2/3` at `t = 0`. Its Fourier
transform is `π (1 - ξ²)` on `[-1, 1]` and zero outside. -/
noncomputable def kernel (t : ℝ) : ℝ :=
  if t = 0 then 2 / 3 else 2 * (Real.sin t - t * Real.cos t) / t ^ 3

end Proof
