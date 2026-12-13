/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs

/-!
# Small moves (paper, Lemma 2.1)

Every eigenvalue of `A + V` lies within `‖V‖` of an eigenvalue of `A`. Take a unit eigenvector
`v` of `A + V` with eigenvalue `μ`. Then `(A - μ) v = -V v` has norm at most `‖V‖`; expanded in
an orthonormal eigenbasis of `A`, its squared norm is `∑ |λ_k - μ|² |⟪e_k, v⟫|² ≥ δ²`, where `δ`
is the distance from `μ` to the nearest eigenvalue of `A`.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

/-- An eigenvector of a Hermitian matrix, acting on Euclidean space. -/
theorem toEuclideanLin_eigenvectorBasis {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)
    (k : Fin n) :
    toEuclideanLin M (hM.eigenvectorBasis k) = (hM.eigenvalues k : ℂ) • hM.eigenvectorBasis k := by
  have h := hM.mulVec_eigenvectorBasis k
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
  change WithLp.toLp 2 (M *ᵥ WithLp.ofLp (hM.eigenvectorBasis k)) = _
  rw [h, WithLp.toLp_smul, WithLp.toLp_ofLp]
  rfl

/-- **Small moves.** Every eigenvalue of `A + V` lies within `‖V‖` of an eigenvalue of `A`. -/
theorem small_moves (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian)
    (i : Fin n) : ∃ j, |(hA.add hV).eigenvalues i - hA.eigenvalues j| ≤ ‖V‖ := by
  set hB := hA.add hV with hB_def
  set μ := hB.eigenvalues i
  set v := hB.eigenvectorBasis i
  set e := hA.eigenvectorBasis
  obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ
    (fun k => |μ - hA.eigenvalues k|) ⟨i, Finset.mem_univ _⟩
  refine ⟨j, ?_⟩
  set δ := |μ - hA.eigenvalues j|
  have hv1 : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  set y : EuclideanSpace ℂ (Fin n) := toEuclideanLin A v - (μ : ℂ) • v with hy_def
  -- `(A - μ) v = -V v`
  have hy : y = -(toEuclideanLin V v) := by
    have hBv := toEuclideanLin_eigenvectorBasis hB i
    rw [show toEuclideanLin (A + V) = toEuclideanLin A + toEuclideanLin V from map_add _ A V,
      LinearMap.add_apply] at hBv
    rw [hy_def, ← hBv]
    abel
  have hupper : ‖y‖ ≤ ‖V‖ := by
    rw [hy, norm_neg]
    calc ‖toEuclideanLin V v‖ = ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (V *ᵥ v)‖ := rfl
      _ ≤ ‖V‖ * ‖v‖ := l2_opNorm_mulVec V v
      _ = ‖V‖ := by rw [hv1, mul_one]
  -- coefficients in the eigenbasis of `A`
  have hcoef : ∀ k, inner ℂ (e k) y = ((hA.eigenvalues k : ℂ) - μ) * inner ℂ (e k) v := by
    intro k
    have hsym := (isSymmetric_toEuclideanLin_iff.mpr hA) (e k) v
    rw [hy_def, inner_sub_right, ← hsym, toEuclideanLin_eigenvectorBasis hA k, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
    ring
  have hsq : δ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [← e.sum_sq_norm_inner_right y]
    calc δ ^ 2 = δ ^ 2 * ‖v‖ ^ 2 := by rw [hv1]; ring
      _ = ∑ k, δ ^ 2 * ‖inner ℂ (e k) v‖ ^ 2 := by
        rw [← e.sum_sq_norm_inner_right v, Finset.mul_sum]
      _ ≤ ∑ k, ‖inner ℂ (e k) y‖ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [hcoef k, norm_mul, mul_pow]
        have hk : δ ≤ ‖(hA.eigenvalues k : ℂ) - μ‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
          exact hj k (Finset.mem_univ _)
        have hδ0 : 0 ≤ δ := abs_nonneg _
        gcongr
  have hlower : δ ≤ ‖y‖ := by
    have hδ0 : 0 ≤ δ := abs_nonneg _
    nlinarith [norm_nonneg y]
  linarith

end Proof
