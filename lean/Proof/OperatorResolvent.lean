/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Proof.OperatorDefs
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Paper Section 3, Step 2: the Neumann inverse and its domain identities -/

@[expose] public section

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For a self-adjoint operator and a real shift, an everywhere-defined right inverse is
automatically a left inverse as well. Every occurrence of the unbounded operator has its domain. -/
theorem resolvent_right_identity_of_left (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ A.domain)
    (hleft : ∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y) :
    ∀ x : A.domain, R (A x - (r : ℂ) • (x : E)) = (x : E) := by
  have hformal : A.IsFormalAdjoint A := by
    have h := LinearPMap.adjoint_isFormalAdjoint hA.dense_domain
    rwa [LinearPMap.isSelfAdjoint_def.mp hA] at h
  have hshift (z w : A.domain) :
      inner ℂ (A z - (r : ℂ) • (z : E)) (w : E) =
        inner ℂ (z : E) (A w - (r : ℂ) • (w : E)) := by
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hformal, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal]
  have hker (z : A.domain) (hz : A z - (r : ℂ) • (z : E) = 0) : (z : E) = 0 := by
    have h := hshift z ⟨R (z : E), hR (z : E)⟩
    rw [hz, inner_zero_left, hleft] at h
    exact inner_self_eq_zero.mp h.symm
  intro x
  let y := A x - (r : ℂ) • (x : E)
  let z : A.domain := ⟨R y, hR y⟩ - x
  have hz : A z - (r : ℂ) • (z : E) = 0 := by
    change A (⟨R y, hR y⟩ - x) - (r : ℂ) • (R y - (x : E)) = 0
    rw [LinearPMap.map_sub, smul_sub]
    calc
      (A ⟨R y, hR y⟩ - A x) - ((r : ℂ) • R y - (r : ℂ) • (x : E)) =
          (A ⟨R y, hR y⟩ - (r : ℂ) • R y) - (A x - (r : ℂ) • (x : E)) := by
        abel
      _ = 0 := by
        rw [hleft]
        exact sub_self y
  have hzero := hker z hz
  change R y - (x : E) = 0 at hzero
  exact sub_eq_zero.mp hzero

/-- A bounded right resolvent taking values in the self-adjoint domain excludes a spectral point. -/
theorem not_mem_spectrum_of_left_resolvent (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (r : ℝ) (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ A.domain)
    (hleft : ∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y) : r ∉ operatorSpectrum A := by
  classical
  change ¬¬ ∃ (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ A.domain),
    (∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y) ∧
      ∀ x : A.domain, R (A x - (r : ℂ) • (x : E)) = (x : E)
  exact not_not.mpr ⟨R, hR, hleft, resolvent_right_identity_of_left A hA r R hR hleft⟩

/-- A real resolvent survives any bounded perturbation satisfying the Neumann norm condition.
The inverse is `R (I + V R)⁻¹`, so its range lies in the original unbounded domain. -/
theorem not_mem_spectrum_boundedPerturbation_of_resolvent
    (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) (r : ℝ) (R : E →L[ℂ] E)
    (hR : ∀ y, R y ∈ A.domain)
    (hleft : ∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y)
    (hright : ∀ x : A.domain, R (A x - (r : ℂ) • (x : E)) = (x : E))
    (hsmall : ‖V * R‖ < 1) : r ∉ operatorSpectrum (boundedPerturbation A V) := by
  classical
  let K := Units.oneSub (-(V * R)) (by simpa only [norm_neg] using hsmall)
  let S : E →L[ℂ] E := K.inv
  have hK : K.val = 1 + V * R := by
    change 1 - -(V * R) = 1 + V * R
    rw [sub_neg_eq_add]
  have hKS : (1 + V * R) * S = 1 := by
    rw [← hK]
    exact K.val_inv
  have hSK : S * (1 + V * R) = 1 := by
    rw [← hK]
    exact K.inv_val
  change ¬¬ ∃ (RB : E →L[ℂ] E) (hRB : ∀ y, RB y ∈ (boundedPerturbation A V).domain),
    (∀ y, boundedPerturbation A V ⟨RB y, hRB y⟩ - (r : ℂ) • RB y = y) ∧
      ∀ x : (boundedPerturbation A V).domain,
        RB (boundedPerturbation A V x - (r : ℂ) • (x : E)) = (x : E)
  apply not_not.mpr
  refine ⟨R * S, (fun y => hR (S y)), ?_, ?_⟩
  · intro y
    change A ⟨R (S y), hR (S y)⟩ + V (R (S y)) - (r : ℂ) • R (S y) = y
    calc
      A ⟨R (S y), hR (S y)⟩ + V (R (S y)) - (r : ℂ) • R (S y) =
          (A ⟨R (S y), hR (S y)⟩ - (r : ℂ) • R (S y)) + V (R (S y)) := by abel
      _ = S y + V (R (S y)) := by rw [hleft]
      _ = ((1 + V * R) * S) y := by
        rw [mul_apply_eq_comp, add_apply, one_apply_eq_self, mul_apply_eq_comp]
      _ = y := by rw [hKS, one_apply_eq_self]
  · intro x
    change A.domain at x
    change R (S (A x + V (x : E) - (r : ℂ) • (x : E))) = (x : E)
    have hfactor : A x + V (x : E) - (r : ℂ) • (x : E) =
        (1 + V * R) (A x - (r : ℂ) • (x : E)) := by
      rw [add_apply, one_apply_eq_self, mul_apply_eq_comp, hright]
      abel
    rw [hfactor]
    change R ((S * (1 + V * R)) (A x - (r : ℂ) • (x : E))) = (x : E)
    rw [hSK, one_apply_eq_self, hright]

end Proof.Operator
