/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Paper Section 3, Step 7: a uniform norm bound for two orthogonal projections -/

@[expose] public section

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem projection_idem_apply (P : E →L[ℂ] E) (hP : IsIdempotentElem P) (x : E) :
    P (P x) = P x := by
  change (P * P) x = P x
  rw [hP]

theorem projection_orthogonal (P : E →L[ℂ] E) (hPs : IsSelfAdjoint P)
    (hPi : IsIdempotentElem P) (x y : E) : inner ℂ (x - P x) (P y) = 0 := by
  calc
    inner ℂ (x - P x) (P y) = inner ℂ (P (x - P x)) y := (hPs.isSymmetric _ _).symm
    _ = 0 := by rw [map_sub, projection_idem_apply P hPi, sub_self, inner_zero_left]

theorem projection_pythagoras (P : E →L[ℂ] E) (hPs : IsSelfAdjoint P)
    (hPi : IsIdempotentElem P) (x : E) : ‖x‖ ^ 2 = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = ‖(x - P x) + P x‖ ^ 2 := by rw [sub_add_cancel]
    _ = ‖x - P x‖ ^ 2 + ‖P x‖ ^ 2 := by
      simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
        (projection_orthogonal P hPs hPi x x)
    _ = ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 := add_comm _ _

/-- Two positive uniform visibility bounds give a strict operator-norm gap bound.
No finite dimension or norm-attaining vector is assumed. -/
theorem norm_sub_projections_lt_one (P Q : E →L[ℂ] E)
    (hPs : IsSelfAdjoint P) (hPi : IsIdempotentElem P)
    (hQs : IsSelfAdjoint Q) (hQi : IsIdempotentElem Q)
    (γ : ℝ) (hγ : 0 < γ)
    (boundP : ∀ x, P x = x → γ * ‖x‖ ≤ ‖Q x‖)
    (boundI : ∀ x, P x = 0 → γ * ‖x‖ ≤ ‖x - Q x‖) : ‖P - Q‖ < 1 := by
  have hbound : ∀ z, ‖(P - Q) z‖ ≤ Real.sqrt (1 - γ ^ 2) * ‖z‖ := by
    intro z
    have hdiff : (P - Q) z = (P z - Q (P z)) - Q (z - P z) := by
      rw [sub_apply, map_sub]
      abel
    have hsq : ‖(P z - Q (P z)) - Q (z - P z)‖ ^ 2 ≤ (1 - γ ^ 2) * ‖z‖ ^ 2 := by
      have horth := projection_orthogonal Q hQs hQi (P z) (z - P z)
      rw [norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero]
      have hq1 := projection_pythagoras Q hQs hQi (P z)
      have hq2 := projection_pythagoras Q hQs hQi (z - P z)
      have hp1 := projection_pythagoras P hPs hPi z
      have hidem := projection_idem_apply P hPi z
      have b1 := boundP (P z) hidem
      have b2 := boundI (z - P z) (by rw [map_sub, hidem, sub_self])
      have b1' := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) b1 2
      have b2' := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) b2 2
      rw [mul_pow] at b1' b2'
      rw [hp1]
      nlinarith
    rw [hdiff]
    calc
      ‖(P z - Q (P z)) - Q (z - P z)‖ =
          Real.sqrt (‖(P z - Q (P z)) - Q (z - P z)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 - γ ^ 2) * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 - γ ^ 2) * ‖z‖ := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hle : ‖P - Q‖ ≤ Real.sqrt (1 - γ ^ 2) :=
    ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
  have hlt : Real.sqrt (1 - γ ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  exact hle.trans_lt hlt

end Proof.Operator
