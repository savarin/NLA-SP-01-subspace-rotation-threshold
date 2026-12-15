/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Proof.BlindSpot
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Spectral.PVM.PhaseApprox

/-! # Paper Section 3, Step 6: finite phase sums and their dominated limit

Nearest-point simple functions keep the representatives inside the original spectral sets.
-/

@[expose] public section

open Filter MeasureTheory

namespace Proof.Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem inner_phases (t s r : ℝ) (x y : E) :
    inner ℂ (Complex.exp (↑t * ↑s * Complex.I) • x)
      (Complex.exp (↑t * ↑r * Complex.I) • y) =
      Complex.exp (↑t * ↑(r - s) * Complex.I) * inner ℂ x y := by
  rw [inner_smul_left, inner_smul_right]
  change (starRingEnd ℂ) (Complex.exp (↑t * ↑s * Complex.I)) *
    (Complex.exp (↑t * ↑r * Complex.I) * inner ℂ x y) = _
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 1
  congr 1
  push_cast
  ring

theorem integrable_kernel_phase (ξ : ℝ) :
    Integrable (fun t : ℝ => (kernel t : ℂ) * Complex.exp (↑t * ↑ξ * Complex.I)) := by
  refine integrable_kernel.ofReal.mul_bdd (c := 1) ?_ (Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (↑t * ↑ξ * Complex.I)).aestronglyMeasurable
  · rw [show (↑t * ↑ξ * Complex.I : ℂ) = ↑(t * ξ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- Every separated pair in two finite phase sums is annihilated, including frequency endpoints. -/
theorem integral_kernel_inner_finite_phases_eq_zero {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (s : ι → ℝ) (r : κ → ℝ) (x : ι → E) (y : κ → E)
    (hsep : ∀ i ∈ I, ∀ j ∈ J, 1 ≤ |r j - s i|) :
    (∫ t : ℝ, (kernel t : ℂ) *
      inner ℂ (∑ i ∈ I, Complex.exp (↑t * ↑(s i) * Complex.I) • x i)
        (∑ j ∈ J, Complex.exp (↑t * ↑(r j) * Complex.I) • y j)) = 0 := by
  have hsum (t : ℝ) : (kernel t : ℂ) *
      inner ℂ (∑ i ∈ I, Complex.exp (↑t * ↑(s i) * Complex.I) • x i)
        (∑ j ∈ J, Complex.exp (↑t * ↑(r j) * Complex.I) • y j) =
      ∑ i ∈ I, ∑ j ∈ J, ((kernel t : ℂ) *
        Complex.exp (↑t * ↑(r j - s i) * Complex.I)) * inner ℂ (x i) (y j) := by
    simp_rw [sum_inner, inner_sum, inner_phases, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hsum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _
    (fun j _ => (integrable_kernel_phase _).mul_const _))]
  apply Finset.sum_eq_zero
  intro i hi
  rw [integral_finsetSum _ (fun j _ => (integrable_kernel_phase _).mul_const _)]
  apply Finset.sum_eq_zero
  intro j hj
  rw [integral_mul_const, kernel_fourier_eq_zero (hsep i hi j hj), zero_mul]

/-- The uniform norm bounds in the paper justify passing finite cancellation to the limit. -/
theorem integral_kernel_inner_eq_zero_of_approximations
    (X Y : ℝ → E) (Xn Yn : ℕ → ℝ → E) (x y : E)
    (hmeas : ∀ n, AEStronglyMeasurable (fun t => inner ℂ (Xn n t) (Yn n t)))
    (hX : ∀ n t, ‖Xn n t‖ ≤ ‖x‖) (hY : ∀ n t, ‖Yn n t‖ ≤ ‖y‖)
    (hlimX : ∀ t, Tendsto (fun n => Xn n t) atTop (nhds (X t)))
    (hlimY : ∀ t, Tendsto (fun n => Yn n t) atTop (nhds (Y t)))
    (hzero : ∀ n, (∫ t : ℝ, (kernel t : ℂ) * inner ℂ (Xn n t) (Yn n t)) = 0) :
    (∫ t : ℝ, (kernel t : ℂ) * inner ℂ (X t) (Y t)) = 0 := by
  have hlim : Tendsto (fun n => ∫ t : ℝ, (kernel t : ℂ) * inner ℂ (Xn n t) (Yn n t))
      atTop (nhds (∫ t : ℝ, (kernel t : ℂ) * inner ℂ (X t) (Y t))) := by
    apply tendsto_integral_of_dominated_convergence (fun t => |kernel t| * (‖x‖ * ‖y‖))
    · intro n
      exact integrable_kernel.ofReal.aestronglyMeasurable.mul (hmeas n)
    · exact integrable_kernel.abs.mul_const _
    · intro n
      apply Eventually.of_forall
      intro t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hX n t) (hY n t) (norm_nonneg _) (norm_nonneg _))
    · apply Eventually.of_forall
      intro t
      exact tendsto_const_nhds.mul ((hlimX t).inner (hlimY t))
  have hconst : Tendsto (fun n => ∫ t : ℝ, (kernel t : ℂ) * inner ℂ (Xn n t) (Yn n t))
      atTop (nhds 0) := by
    simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (nhds 0))
  exact tendsto_nhds_unique hlim hconst

variable [CompleteSpace E]

/-- The operator blind spot for two arbitrary PVMs and separated Borel spectral subspaces.
Only the separate spectral measures are used; no product spectral measure is assumed. -/
theorem integral_kernel_inner_phaseGroups_eq_zero
    (P Q : PVM E) (S T : Set ℝ) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hSne : S.Nonempty) (hTne : T.Nonempty) (a : ℝ) (ha : 0 < a)
    (hsep : ∀ s ∈ S, ∀ r ∈ T, a ≤ |r - s|)
    (x y : E) (hx : P.proj S x = x) (hy : Q.proj T y = y) :
    (∫ t : ℝ, (kernel t : ℂ) * inner ℂ (P.phaseUnitaryGroup.toFun (t / a) x)
      (Q.phaseUnitaryGroup.toFun (t / a) y)) = 0 := by
  classical
  obtain ⟨s₀, hs₀⟩ := hSne
  obtain ⟨r₀, hr₀⟩ := hTne
  let Xn : ℕ → ℝ → E := fun n t => P.phaseApprox S s₀ hs₀ a t n x
  let Yn : ℕ → ℝ → E := fun n t => Q.phaseApprox T r₀ hr₀ a t n y
  have hexp (R : PVM E) (Z : Set ℝ) (z₀ : ℝ) (hz₀ : z₀ ∈ Z)
      (z : E) (n : ℕ) (t : ℝ) :
      R.phaseApprox Z z₀ hz₀ a t n z =
        ∑ r ∈ (SimpleFunc.approxOn id measurable_id Z z₀ hz₀ n).range,
          Complex.exp (↑t * ↑(r / a) * Complex.I) •
            R.proj ((SimpleFunc.approxOn id measurable_id Z z₀ hz₀ n) ⁻¹' {r}) z := by
    rw [PVM.phaseApprox, PVM.simpleIntegral_map]
    simp only [sum_apply, smul_apply]
  have hX : ∀ n t, ‖Xn n t‖ ≤ ‖x‖ := by
    intro n t
    calc
      ‖Xn n t‖ ≤ ‖P.phaseApprox S s₀ hs₀ a t n‖ * ‖x‖ :=
        (P.phaseApprox S s₀ hs₀ a t n).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right
        (P.norm_phaseApprox_le S s₀ hs₀ a t n) (norm_nonneg _)
      _ = ‖x‖ := one_mul _
  have hY : ∀ n t, ‖Yn n t‖ ≤ ‖y‖ := by
    intro n t
    calc
      ‖Yn n t‖ ≤ ‖Q.phaseApprox T r₀ hr₀ a t n‖ * ‖y‖ :=
        (Q.phaseApprox T r₀ hr₀ a t n).le_opNorm y
      _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right
        (Q.norm_phaseApprox_le T r₀ hr₀ a t n) (norm_nonneg _)
      _ = ‖y‖ := one_mul _
  have hmeas : ∀ n, AEStronglyMeasurable (fun t => inner ℂ (Xn n t) (Yn n t)) := by
    intro n
    have hcX : Continuous (Xn n) := by
      have heq : Xn n = _ := funext (hexp P S s₀ hs₀ x n)
      rw [heq]
      fun_prop
    have hcY : Continuous (Yn n) := by
      have heq : Yn n = _ := funext (hexp Q T r₀ hr₀ y n)
      rw [heq]
      fun_prop
    exact (hcX.inner hcY).aestronglyMeasurable
  have hzero : ∀ n, (∫ t : ℝ, (kernel t : ℂ) * inner ℂ (Xn n t) (Yn n t)) = 0 := by
    intro n
    dsimp only [Xn, Yn]
    simp_rw [hexp]
    apply integral_kernel_inner_finite_phases_eq_zero
    intro s hs r hr
    have hsS : s ∈ S := by
      obtain ⟨u, rfl⟩ := SimpleFunc.mem_range.mp hs
      exact SimpleFunc.approxOn_mem measurable_id hs₀ n u
    have hrT : r ∈ T := by
      obtain ⟨u, rfl⟩ := SimpleFunc.mem_range.mp hr
      exact SimpleFunc.approxOn_mem measurable_id hr₀ n u
    rw [← sub_div, abs_div, abs_of_pos ha, le_div_iff₀ ha, one_mul]
    exact hsep s hsS r hrT
  exact integral_kernel_inner_eq_zero_of_approximations _ _ Xn Yn x y hmeas hX hY
    (fun t => P.tendsto_phaseApprox S hS s₀ hs₀ a t x hx)
    (fun t => Q.tendsto_phaseApprox T hT r₀ hr₀ a t y hy) hzero

end Proof.Operator
