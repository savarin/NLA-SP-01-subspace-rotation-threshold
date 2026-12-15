/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Proof.OperatorPerturbation
public import Spectral.Stone.Relative
public import Proof.SpeedLimit
public import Proof.Score

/-! # Paper Section 3, Steps 3–5: velocity on every vector and the scalar score -/

@[expose] public section

open MeasureTheory

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The generators of the two canonical groups have the same domain and difference `V`. -/
theorem generator_difference (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) :
    let U := selfAdjoint_generates_unitary_group A hA
    let T := selfAdjoint_generates_unitary_group (boundedPerturbation A V)
      (boundedPerturbation_isSelfAdjoint A hA V hV)
    U.generator.domain = T.generator.domain ∧
      ∀ (y : E) (hU : y ∈ U.generator.domain) (hT : y ∈ T.generator.domain),
        T.generator ⟨y, hT⟩ - U.generator ⟨y, hU⟩ = V y := by
  let U := selfAdjoint_generates_unitary_group A hA
  let T := selfAdjoint_generates_unitary_group (boundedPerturbation A V)
    (boundedPerturbation_isSelfAdjoint A hA V hV)
  have hU : U.generator = A := selfAdjoint_generates_unitary_group_generator A hA
  have hT : T.generator = boundedPerturbation A V :=
    selfAdjoint_generates_unitary_group_generator _ _
  constructor
  · rw [hU, hT]
    rfl
  · intro y hyU hyT
    have hyA : y ∈ A.domain := by rw [← hU]; exact hyU
    have hyB : y ∈ (boundedPerturbation A V).domain := by rw [← hT]; exact hyT
    have hUy : U.generator ⟨y, hyU⟩ = A ⟨y, hyA⟩ :=
      (LinearPMap.ext_iff.mp hU).2 (hf := hyU) (hg := hyA)
    have hTy : T.generator ⟨y, hyT⟩ = (boundedPerturbation A V) ⟨y, hyB⟩ :=
      (LinearPMap.ext_iff.mp hT).2 (hf := hyT) (hg := hyB)
    rw [hTy, hUy]
    change y ∈ A.domain at hyB
    change A ⟨y, hyB⟩ + V y - A ⟨y, hyA⟩ = V y
    abel

/-- The relative unitary motion, with the paper's time scale `a`. -/
noncomputable def drift (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (a t : ℝ) : E →L[ℂ] E :=
  StrongContUnitary.relative (selfAdjoint_generates_unitary_group A hA)
    (selfAdjoint_generates_unitary_group (boundedPerturbation A V)
      (boundedPerturbation_isSelfAdjoint A hA V hV)) (t / a)

/-- Its everywhere-defined bounded velocity. The scalar here is real, as in `HasDerivAt`. -/
noncomputable def driftVelocity (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (a t : ℝ) : E →L[ℂ] E :=
  a⁻¹ • StrongContUnitary.relativeVelocity (selfAdjoint_generates_unitary_group A hA)
    (selfAdjoint_generates_unitary_group (boundedPerturbation A V)
      (boundedPerturbation_isSelfAdjoint A hA V hV)) V (t / a)

variable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)

/-- The derivative is valid even for vectors outside `A.domain`. -/
theorem hasDerivAt_drift (a t : ℝ) (x : E) :
    HasDerivAt (fun s => drift A hA V hV a s x) (driftVelocity A hA V hV a t x) t := by
  have hdata := generator_difference A hA V hV
  have h := StrongContUnitary.relative_hasDerivAt _ _ V hdata.1 hdata.2 x (t / a)
  simpa only [drift, driftVelocity, Function.comp_def, id_eq, one_div,
    smul_apply] using h.scomp t ((hasDerivAt_id t).div_const a)

theorem norm_drift (a t : ℝ) (x : E) : ‖drift A hA V hV a t x‖ = ‖x‖ := by
  exact StrongContUnitary.norm_relative_apply _ _ _ _

theorem drift_zero (a : ℝ) (x : E) : drift A hA V hV a 0 x = x := by
  simp only [drift, zero_div, StrongContUnitary.relative, neg_zero,
    StrongContUnitary.zero, one_mul, one_apply_eq_self]

theorem norm_driftVelocity_le {a : ℝ} (ha : 0 < a) (t : ℝ) (x : E) :
    ‖driftVelocity A hA V hV a t x‖ ≤ (‖V‖ / a) * ‖x‖ := by
  rw [driftVelocity, smul_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha]
  calc
    a⁻¹ * ‖StrongContUnitary.relativeVelocity _ _ V (t / a) x‖ ≤
        a⁻¹ * (‖V‖ * ‖x‖) :=
      mul_le_mul_of_nonneg_left (StrongContUnitary.norm_relativeVelocity_apply_le _ _ _ _ _)
        (inv_nonneg.mpr ha.le)
    _ = (‖V‖ / a) * ‖x‖ := by ring

/-- The scalar positive-score estimate now holds on every complex Hilbert space. -/
theorem score_drift {a : ℝ} (ha : 0 < a) (hVa : ‖V‖ ≤ a) {x : E} (hx : ‖x‖ = 1) :
    (1 - (‖V‖ / a) ^ 2) * ((∫ t : ℝ, (Real.sin t / t) ^ 2) / 2) ≤
      ∫ t : ℝ, kernel t * (inner ℂ x (drift A hA V hV a t x)).re := by
  let c := ‖V‖ / a
  let w := fun t => drift A hA V hV a t x
  let w' := fun t => driftVelocity A hA V hV a t x
  have hc0 : 0 ≤ c := div_nonneg (norm_nonneg _) ha.le
  have hc1 : c ≤ 1 := (div_le_one ha).mpr hVa
  have hw : ∀ t, ‖w t‖ = 1 := fun t => (norm_drift A hA V hV a t x).trans hx
  have hderiv : ∀ t, HasDerivAt w (w' t) t := fun t => hasDerivAt_drift A hA V hV a t x
  have hspeed : ∀ t, ‖w' t‖ ≤ c := by
    intro t
    simpa only [hx, mul_one] using norm_driftVelocity_le A hA V hV ha t x
  have hSL := fun t => speed_limit hx hw hderiv hspeed t
  have hbound : ∀ t, |(inner ℂ x (w t)).re| ≤ 1 := fun t =>
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hx, hw t, one_mul]))
  have hnear : ∀ t, 1 - (inner ℂ x (w t)).re ≤ c ^ 2 * t ^ 2 / 2 := by
    intro t
    have hmv : ‖w t - w 0‖ ≤ c * ‖t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
        (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hspeed s)
        convex_univ trivial trivial
    have hw0 : w 0 = x := drift_zero A hA V hV a x
    rw [hw0, sub_zero, Real.norm_eq_abs, ← norm_sub_rev] at hmv
    have hsq : ‖x - w t‖ ^ 2 = 2 - 2 * (inner ℂ x (w t)).re := by
      rw [norm_sub_sq (𝕜 := ℂ), hw t, hx, RCLike.re_to_complex]
      ring
    have h1 : ‖x - w t‖ ^ 2 ≤ (c * |t|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hmv 2
    rw [mul_pow, sq_abs] at h1
    linarith
  exact score_lower_bound hc0 hc1 (fun t => (hSL t).1) hbound (fun t => (hSL t).2) hnear

end Proof.Operator
