/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Proof.OperatorVelocity
public import Proof.OperatorGeometry
public import Proof.OperatorBlindSpot
public import Spectral.Stone.Representation

/-! # Operator assembly from the two spectral cancellation statements

Spectral localization must still supply the cross-separated components for the catalog target.
-/

@[expose] public section

open MeasureTheory

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A) (V : E →L[ℂ] E) (hV : IsSelfAdjoint V)

theorem integrable_kernel_drift (a : ℝ) (x y : E) :
    Integrable (fun t => (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t y)) := by
  have hc : Continuous (fun t => drift A hA V hV a t y) :=
    continuous_iff_continuousAt.2 (fun t => (hasDerivAt_drift A hA V hV a t y).continuousAt)
  refine integrable_kernel.ofReal.mul_bdd (c := ‖x‖ * ‖y‖)
    (continuous_const.inner hc).aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  exact (norm_inner_le_norm _ _).trans (by rw [norm_drift])

theorem norm_integral_kernel_drift_le (a : ℝ) (x y : E) :
    ‖∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t y)‖ ≤
      (∫ t, |kernel t|) * (‖x‖ * ‖y‖) := by
  calc
    ‖∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t y)‖ ≤
        ∫ t, |kernel t| * (‖x‖ * ‖y‖) := by
      refine norm_integral_le_of_norm_le (integrable_kernel.abs.mul_const _)
        (Filter.Eventually.of_forall fun t => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      exact (norm_inner_le_norm _ _).trans (by rw [norm_drift])
    _ = (∫ t, |kernel t|) * (‖x‖ * ‖y‖) := integral_mul_const _ _

theorem visible_bound {a : ℝ} (ha : 0 < a) (hVa : ‖V‖ ≤ a) {x y : E} (hx : ‖x‖ = 1)
    (hblind : (∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t (x - y))) = 0) :
    (1 - (‖V‖ / a) ^ 2) * ((∫ t, (Real.sin t / t) ^ 2) / 2) ≤
      (∫ t, |kernel t|) * ‖y‖ := by
  have hs := score_drift A hA V hV ha hVa hx
  have h1 : (∫ t, kernel t * (inner ℂ x (drift A hA V hV a t x)).re) =
      (∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t x)).re := by
    rw [← RCLike.re_to_complex, ← integral_re (integrable_kernel_drift A hA V hV a x x)]
    congr 1
    funext t
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have h2 : (∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t x)) =
      (∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t y)) +
        ∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t (x - y)) := by
    rw [← integral_add (integrable_kernel_drift A hA V hV a x y)
      (integrable_kernel_drift A hA V hV a x (x - y))]
    congr 1
    funext t
    rw [map_sub, inner_sub_right]
    ring
  rw [hblind, add_zero] at h2
  calc
    (1 - (‖V‖ / a) ^ 2) * ((∫ t, (Real.sin t / t) ^ 2) / 2) ≤
        ∫ t, kernel t * (inner ℂ x (drift A hA V hV a t x)).re := hs
    _ = (∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t y)).re := by rw [h1, h2]
    _ ≤ ‖∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t y)‖ := Complex.re_le_norm _
    _ ≤ (∫ t, |kernel t|) * (‖x‖ * ‖y‖) := norm_integral_kernel_drift_le A hA V hV a x y
    _ = (∫ t, |kernel t|) * ‖y‖ := by rw [hx, one_mul]

/-- The kernel score and projection geometry reduce the operator theorem to two blind spots. -/
theorem half_gap_of_blind (P Q : E →L[ℂ] E)
    (hPs : IsSelfAdjoint P) (hPi : IsIdempotentElem P)
    (hQs : IsSelfAdjoint Q) (hQi : IsIdempotentElem Q)
    (a : ℝ) (ha : 0 < a) (hVa : ‖V‖ < a)
    (blindP : ∀ x : E, ‖x‖ = 1 → P x = x →
      (∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t (x - Q x))) = 0)
    (blindI : ∀ x : E, ‖x‖ = 1 → P x = 0 →
      (∫ t, (kernel t : ℂ) * inner ℂ x (drift A hA V hV a t (Q x))) = 0) :
    ‖P - Q‖ < 1 := by
  let κ := (∫ t, (Real.sin t / t) ^ 2) / 2
  let L := ∫ t, |kernel t|
  let γ := (1 - (‖V‖ / a) ^ 2) * κ / (L + 1)
  have hL : 0 ≤ L := integral_nonneg (fun t => abs_nonneg _)
  have hκ : 0 < κ := by have := sinc_sq_integral_pos; positivity
  have hc : 0 < 1 - (‖V‖ / a) ^ 2 := by
    have h1 : ‖V‖ / a < 1 := (div_lt_one ha).mpr hVa
    have h0 : 0 ≤ ‖V‖ / a := div_nonneg (norm_nonneg _) ha.le
    nlinarith
  have hγ : 0 < γ := by positivity
  have hγL : ∀ y : E, (1 - (‖V‖ / a) ^ 2) * κ ≤ L * ‖y‖ → γ ≤ ‖y‖ := by
    intro y h
    dsimp only [γ]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg y]
  have hscale : ∀ u : E, u ≠ 0 →
      ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 ∧
        ∀ w : E, ‖((‖u‖⁻¹ : ℝ) : ℂ) • w‖ = ‖u‖⁻¹ * ‖w‖ := by
    intro u hu
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hw : ∀ w : E, ‖((‖u‖⁻¹ : ℝ) : ℂ) • w‖ = ‖u‖⁻¹ * ‖w‖ := by
      intro w
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    refine ⟨?_, hw⟩
    rw [hw, inv_mul_cancel₀ hn.ne']
  apply norm_sub_projections_lt_one P Q hPs hPi hQs hQi γ hγ
  · intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    obtain ⟨hx1, hxw⟩ := hscale u hu0
    let x := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hpx : P x = x := by dsimp only [x]; rw [map_smul, hu]
    have h := hγL (Q x) (visible_bound A hA V hV ha hVa.le hx1 (blindP x hx1 hpx))
    dsimp only [x] at h
    rw [map_smul, hxw] at h
    rw [le_inv_mul_iff₀ (norm_pos_iff.mpr hu0)] at h
    linarith
  · intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    obtain ⟨hx1, hxw⟩ := hscale u hu0
    let x := ((‖u‖⁻¹ : ℝ) : ℂ) • u
    have hpx : P x = 0 := by dsimp only [x]; rw [map_smul, hu, smul_zero]
    have hblind : (∫ t, (kernel t : ℂ) *
        inner ℂ x (drift A hA V hV a t (x - (x - Q x)))) = 0 := by
      simpa only [sub_sub_cancel] using blindI x hx1 hpx
    have h := hγL (x - Q x) (visible_bound A hA V hV ha hVa.le hx1 hblind)
    dsimp only [x] at h
    rw [map_smul, ← smul_sub, hxw] at h
    rw [le_inv_mul_iff₀ (norm_pos_iff.mpr hu0)] at h
    linarith

/-- The drift score is the inner product of the two spectral phase orbits. -/
theorem inner_drift_eq_phaseGroups (P Q : PVM E) (hP : P.Represents A)
    (hQ : Q.Represents (boundedPerturbation A V)) (a t : ℝ) (x y : E) :
    inner ℂ x (drift A hA V hV a t y) =
      inner ℂ (P.phaseUnitaryGroup.toFun (t / a) x) (Q.phaseUnitaryGroup.toFun (t / a) y) := by
  rw [hP.phaseUnitaryGroup_eq hA,
    hQ.phaseUnitaryGroup_eq (boundedPerturbation_isSelfAdjoint A hA V hV)]
  dsimp only [drift, StrongContUnitary.relative]
  rw [mul_apply_eq_comp, ← StrongContUnitary.adjoint_toFun]
  exact ContinuousLinearMap.adjoint_inner_right _ _ _

include hA hV in
/-- Once spectral localization supplies the two complementary components and their cross gaps,
the full Hilbert-space score argument gives the strict projection-norm inequality. -/
theorem half_gap_of_spectral_components (P Q : PVM E) (hP : P.Represents A)
    (hQ : Q.Represents (boundedPerturbation A V)) (S S' T T' : Set ℝ)
    (hS : MeasurableSet S) (hS' : MeasurableSet S')
    (hT : MeasurableSet T) (hT' : MeasurableSet T')
    (hSne : S.Nonempty) (hS'ne : S'.Nonempty) (hTne : T.Nonempty) (hT'ne : T'.Nonempty)
    (hPsum : P.proj S + P.proj S' = 1) (hQsum : Q.proj T + Q.proj T' = 1)
    (a : ℝ) (ha : 0 < a) (hVa : ‖V‖ < a)
    (hsep : ∀ s ∈ S, ∀ r ∈ T', a ≤ |r - s|)
    (hsep' : ∀ s ∈ S', ∀ r ∈ T, a ≤ |r - s|) :
    ‖P.proj S - Q.proj T‖ < 1 := by
  have hPc (z : E) : P.proj S' z = z - P.proj S z := by
    have h := congrArg (fun R : E →L[ℂ] E => R z) hPsum
    simp only [add_apply, one_apply_eq_self] at h
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using h
  have hQc (z : E) : Q.proj T' z = z - Q.proj T z := by
    have h := congrArg (fun R : E →L[ℂ] E => R z) hQsum
    simp only [add_apply, one_apply_eq_self] at h
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using h
  apply half_gap_of_blind A hA V hV (P.proj S) (Q.proj T)
    (P.isOrthogonalProjection S hS).1 (P.isOrthogonalProjection S hS).2
    (Q.isOrthogonalProjection T hT).1 (Q.isOrthogonalProjection T hT).2 a ha hVa
  · intro x _ hpx
    have hy : Q.proj T' (x - Q.proj T x) = x - Q.proj T x := by
      rw [hQc, map_sub, projection_idem_apply _ (Q.isOrthogonalProjection T hT).2,
        sub_self, sub_zero]
    simp_rw [inner_drift_eq_phaseGroups A hA V hV P Q hP hQ]
    exact integral_kernel_inner_phaseGroups_eq_zero P Q S T' hS hT' hSne hT'ne
      a ha hsep x (x - Q.proj T x) hpx hy
  · intro x _ hpx
    have hx : P.proj S' x = x := by rw [hPc, hpx, sub_zero]
    have hy : Q.proj T (Q.proj T x) = Q.proj T x :=
      projection_idem_apply _ (Q.isOrthogonalProjection T hT).2 x
    simp_rw [inner_drift_eq_phaseGroups A hA V hV P Q hP hQ]
    exact integral_kernel_inner_phaseGroups_eq_zero P Q S' T hS' hT hS'ne hTne
      a ha hsep' x (Q.proj T x) hx hy

end Proof.Operator
