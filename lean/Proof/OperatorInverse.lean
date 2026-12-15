/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Proof.OperatorSupport

/-! # Quantitative real resolvents constructed by the measurable spectral calculus -/

@[expose] public section

open MeasureTheory

namespace Proof.Operator

noncomputable def cutReciprocal (r δ s : ℝ) : ℂ :=
  if δ ≤ |s - r| then ((s - r : ℝ) : ℂ)⁻¹ else 0

theorem measurable_cutReciprocal (r δ : ℝ) : Measurable (cutReciprocal r δ) := by
  have hrec : Measurable (fun s : ℝ => ((s - r : ℝ) : ℂ)⁻¹) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_id.sub_const r)).inv
  have habs : Measurable (fun s : ℝ => |s - r|) :=
    (by fun_prop : Continuous (fun s : ℝ => |s - r|)).measurable
  exact hrec.piecewise (measurableSet_le measurable_const habs) measurable_const

theorem norm_cutReciprocal_le (r δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    ‖cutReciprocal r δ s‖ ≤ δ⁻¹ := by
  unfold cutReciprocal
  split_ifs with hs
  · rw [norm_inv, Complex.norm_real, Real.norm_eq_abs]
    exact (inv_le_inv₀ (lt_of_lt_of_le hδ hs) hδ).mpr hs
  · rw [norm_zero]
    exact inv_nonneg.mpr hδ.le

theorem shifted_mul_cutReciprocal (r δ : ℝ) (hδ : 0 < δ) (s : ℝ) (hs : δ ≤ |s - r|) :
    ((s - r : ℝ) : ℂ) * cutReciprocal r δ s = 1 := by
  have hne : s - r ≠ 0 := by intro h; rw [h, abs_zero] at hs; linarith
  rw [cutReciprocal, ite_eq_left hs, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hne)]

theorem norm_coord_mul_cutReciprocal_le (r δ : ℝ) (hδ : 0 < δ) (s : ℝ) :
    ‖(s : ℂ) * cutReciprocal r δ s‖ ≤ 1 + |r| * δ⁻¹ := by
  by_cases hs : δ ≤ |s - r|
  · have heq : (s : ℂ) * cutReciprocal r δ s = 1 + (r : ℂ) * cutReciprocal r δ s := by
      calc
        (s : ℂ) * cutReciprocal r δ s =
            ((s - r : ℝ) : ℂ) * cutReciprocal r δ s + (r : ℂ) * cutReciprocal r δ s := by
          push_cast
          ring
        _ = 1 + (r : ℂ) * cutReciprocal r δ s := by rw [shifted_mul_cutReciprocal r δ hδ s hs]
    rw [heq]
    calc
      ‖1 + (r : ℂ) * cutReciprocal r δ s‖ ≤ 1 + |r| * ‖cutReciprocal r δ s‖ := by
        simpa only [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] using norm_add_le
          (1 : ℂ) ((r : ℂ) * cutReciprocal r δ s)
      _ ≤ 1 + |r| * δ⁻¹ := by gcongr; exact norm_cutReciprocal_le r δ hδ s
  · rw [cutReciprocal, ite_eq_right hs, mul_zero, norm_zero]
    positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Separation of the real spectrum constructs a two-sided resolvent with norm at most `1/δ`. -/
theorem exists_resolvent_of_spectrum_separation (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (P : PVM E) (hP : P.Represents A) (r δ : ℝ) (hδ : 0 < δ)
    (hsep : ∀ s ∈ operatorSpectrum A, δ ≤ |s - r|) :
    ∃ (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ A.domain),
      (∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y) ∧
      (∀ x : A.domain, R (A x - (r : ℂ) • (x : E)) = (x : E)) ∧ ‖R‖ ≤ δ⁻¹ := by
  let f := cutReciprocal r δ
  have hf : Measurable f := measurable_cutReciprocal r δ
  let hbdd : ∃ C, ∀ s, ‖f s‖ ≤ C := ⟨δ⁻¹, norm_cutReciprocal_le r δ hδ⟩
  let coord : ℝ → ℂ := (↑)
  have hcoord : Measurable coord := Complex.continuous_ofReal.measurable
  let prod := coord * f
  have hprod : Measurable prod := hcoord.mul hf
  let hprodBdd : ∃ C, ∀ s, ‖prod s‖ ≤ C :=
    ⟨1 + |r| * δ⁻¹, norm_coord_mul_cutReciprocal_le r δ hδ⟩
  let rg : ℝ → ℂ := fun s => (r : ℂ) * f s
  have hrg : Measurable rg := measurable_const.mul hf
  have hrgBound (s : ℝ) : ‖rg s‖ ≤ |r| * δ⁻¹ := by
    change ‖(r : ℂ) * f s‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_cutReciprocal_le r δ hδ s) (abs_nonneg _)
  let hrgBdd : ∃ C, ∀ s, ‖rg s‖ ≤ C := ⟨|r| * δ⁻¹, hrgBound⟩
  let m := prod - rg
  have hm : Measurable m := hprod.sub hrg
  let hmBdd : ∃ C, ∀ s, ‖m s‖ ≤ C :=
    ⟨(1 + |r| * δ⁻¹) + |r| * δ⁻¹, fun s => (norm_sub_le _ _).trans
      (add_le_add (norm_coord_mul_cutReciprocal_le r δ hδ s) (hrgBound s))⟩
  let R := P.integral f hf hbdd
  have hcoordEq := hP.unboundedIntegral_eq hA
  have hRD (y : E) : R y ∈ (P.unboundedIntegral coord hcoord).domain :=
    P.integral_mem_domain_unboundedIntegral f hf hbdd coord hcoord hprodBdd y
  have hR (y : E) : R y ∈ A.domain := by rw [← hcoordEq]; exact hRD y
  have hAv (y : E) : A ⟨R y, hR y⟩ = P.integral prod hprod hprodBdd y := by
    have heq : P.unboundedIntegral coord hcoord ⟨R y, hRD y⟩ = A ⟨R y, hR y⟩ :=
      (LinearPMap.ext_iff.mp hcoordEq).2 (hf := hRD y) (hg := hR y)
    exact heq.symm.trans (P.unboundedIntegral_integral f hf hbdd coord hcoord hprodBdd y)
  have hrgEq : P.integral rg hrg hrgBdd = (r : ℂ) • R :=
    P.integral_const_mul (r : ℂ) f hf hbdd hrgBdd
  have hae (x : E) : m =ᵐ[P.scalarMeasure x] (fun _ => (1 : ℂ)) := by
    filter_upwards [ae_mem_operatorSpectrum A hA P hP x] with s hs
    change (s : ℂ) * f s - (r : ℂ) * f s = 1
    calc
      (s : ℂ) * f s - (r : ℂ) * f s = ((s - r : ℝ) : ℂ) * f s := by push_cast; ring
      _ = 1 := shifted_mul_cutReciprocal r δ hδ s (hsep s hs)
  have hleft (y : E) : A ⟨R y, hR y⟩ - (r : ℂ) • R y = y := by
    calc
      A ⟨R y, hR y⟩ - (r : ℂ) • R y =
          P.integral prod hprod hprodBdd y - P.integral rg hrg hrgBdd y := by
        rw [hAv, hrgEq, smul_apply]
      _ = P.integral m hm hmBdd y := by
        rw [P.integral_sub prod rg hprod hrg hprodBdd hrgBdd hmBdd, sub_apply]
      _ = P.integral (fun _ : ℝ => (1 : ℂ)) measurable_const ⟨1, fun _ => by simp⟩ y :=
        P.integral_apply_congr_ae m (fun _ => (1 : ℂ)) hm measurable_const hmBdd
          ⟨1, fun _ => by simp⟩ y (hae y)
      _ = y := by rw [P.integral_const_eq, one_smul, one_apply_eq_self]
  refine ⟨R, hR, hleft, resolvent_right_identity_of_left A hA r R hR hleft, ?_⟩
  exact P.norm_integral_le f hf (norm_cutReciprocal_le r δ hδ)

/-- A real point separated from the original spectrum by more than the perturbation norm
is outside the perturbed spectrum, for a generic bounded perturbation. -/
theorem not_mem_perturbed_spectrum_of_separation (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (r δ : ℝ) (hδ : 0 < δ) (hVδ : ‖V‖ < δ)
    (hsep : ∀ s ∈ operatorSpectrum A, δ ≤ |s - r|) :
    r ∉ operatorSpectrum (boundedPerturbation A V) := by
  obtain ⟨P, hP, _⟩ := spectral_theorem_intrinsic A hA
  obtain ⟨R, hR, hleft, hright, hnorm⟩ :=
    exists_resolvent_of_spectrum_separation A hA P hP r δ hδ hsep
  apply not_mem_spectrum_boundedPerturbation_of_resolvent A V r R hR hleft hright
  calc
    ‖V * R‖ ≤ ‖V‖ * ‖R‖ := norm_mul_le _ _
    _ ≤ ‖V‖ * δ⁻¹ := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ < 1 := by
      change ‖V‖ / δ < 1
      exact (div_lt_one hδ).mpr hVδ

/-- Every perturbed real spectral point is within every radius larger than `‖V‖`
of some original real spectral point. -/
theorem perturbed_spectrum_approximation (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (r : ℝ) (hr : r ∈ operatorSpectrum (boundedPerturbation A V))
    (δ : ℝ) (hVδ : ‖V‖ < δ) : ∃ s ∈ operatorSpectrum A, |s - r| < δ := by
  classical
  by_contra hnone
  have hsep : ∀ s ∈ operatorSpectrum A, δ ≤ |s - r| := by
    intro s hs
    exact le_of_not_gt (fun hlt => hnone ⟨s, hs, hlt⟩)
  exact (not_mem_perturbed_spectrum_of_separation A hA V r δ
    ((norm_nonneg V).trans_lt hVδ) hVδ hsep) hr

end Proof.Operator
