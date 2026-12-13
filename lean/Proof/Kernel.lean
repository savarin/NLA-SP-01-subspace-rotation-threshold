/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Facts about the kernel

Used by both hard lemmas (paper, Lemmas 2.3 and 2.4): the closed form of `K`, the bounds
`|K| ≤ 2/3` and `|K(t)| ≤ 4/t²` for `|t| ≥ 1`, continuity, and integrability on `ℝ`.
-/

@[expose] public section

namespace Proof

open Real MeasureTheory intervalIntegral

/-- An antiderivative of `(1 - s²) cos(t s)` in `s`, for `t ≠ 0`. -/
theorem kernel_antideriv {t : ℝ} (ht : t ≠ 0) (s : ℝ) :
    HasDerivAt (fun s => (1 - s ^ 2) * sin (t * s) / t - 2 * s * cos (t * s) / t ^ 2
        + 2 * sin (t * s) / t ^ 3) ((1 - s ^ 2) * cos (t * s)) s := by
  have h1 : HasDerivAt (fun s => t * s) t s := by
    simpa using (hasDerivAt_id' s).const_mul t
  have hs := h1.sin
  have hc := h1.cos
  have hp : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  have h2 : HasDerivAt (fun s : ℝ => 2 * s) 2 s := by
    simpa using (hasDerivAt_id' s).const_mul (2 : ℝ)
  have := (((hp.mul hs).div_const t).sub ((h2.mul hc).div_const (t ^ 2))).add
    ((hs.const_mul 2).div_const (t ^ 3))
  convert this using 1
  field_simp
  ring

theorem kernel_integrand_intervalIntegrable (t : ℝ) :
    IntervalIntegrable (fun s : ℝ => (1 - s ^ 2) * cos (t * s)) volume (-1) 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

/-- The paper's closed form: `K(t) = 2 (sin t - t cos t) / t³` for `t ≠ 0`. -/
theorem kernel_eq {t : ℝ} (ht : t ≠ 0) :
    kernel t = 2 * (sin t - t * cos t) / t ^ 3 := by
  rw [kernel, integral_eq_sub_of_hasDerivAt (fun s _ => kernel_antideriv ht s)
    (kernel_integrand_intervalIntegrable t)]
  simp only [mul_one, mul_neg, sin_neg, cos_neg]
  field_simp
  ring

/-- `|K(t)| ≤ 2/3` for every `t`. -/
theorem abs_kernel_le (t : ℝ) : |kernel t| ≤ 2 / 3 := by
  have hbound : ‖∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * cos (t * s)‖ ≤
      ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) := by
    refine norm_integral_le_of_norm_le (by norm_num) (Filter.Eventually.of_forall fun s hs => ?_)
      (by apply Continuous.intervalIntegrable; fun_prop)
    have hs2 : s ^ 2 ≤ 1 := by
      rcases hs with ⟨h1, h2⟩
      nlinarith
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
  have hval : ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) = 4 / 3 := by
    rw [intervalIntegral.integral_sub (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      integral_pow]
    norm_num
  rw [kernel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [Real.norm_eq_abs, hval] at hbound
  linarith

/-- `|K(t)| ≤ 4 / t²` for `|t| ≥ 1`. -/
theorem abs_kernel_le_of_one_le {t : ℝ} (ht : 1 ≤ |t|) : |kernel t| ≤ 4 / t ^ 2 := by
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, abs_zero] at ht
    norm_num at ht
  have hpos : 0 < |t| := abs_pos.mpr ht0
  rw [kernel_eq ht0, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
  have hnum : |sin t - t * cos t| ≤ 2 * |t| := by
    calc |sin t - t * cos t| ≤ |sin t| + |t * cos t| := abs_sub _ _
      _ ≤ 1 + |t| * 1 := by
        rw [abs_mul]
        gcongr
        · exact abs_sin_le_one t
        · exact abs_cos_le_one t
      _ ≤ 2 * |t| := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← sq_abs t]
  have h3 : |t| ^ 3 = |t| * |t| ^ 2 := by ring
  rw [h3]
  nlinarith [sq_nonneg |t|]

/-- One integrable bound for all `t`: `|K(t)| ≤ 8 / (1 + t²)`. -/
theorem abs_kernel_le_inv_one_add_sq (t : ℝ) : |kernel t| ≤ 8 * (1 + t ^ 2)⁻¹ := by
  rcases le_or_gt 1 |t| with ht | ht
  · calc |kernel t| ≤ 4 / t ^ 2 := abs_kernel_le_of_one_le ht
      _ ≤ 8 * (1 + t ^ 2)⁻¹ := by
        have h1 : 1 ≤ t ^ 2 := by
          have := sq_abs t
          nlinarith [abs_nonneg t]
        rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  · calc |kernel t| ≤ 2 / 3 := abs_kernel_le t
      _ ≤ 8 * (1 + t ^ 2)⁻¹ := by
        have h1 : t ^ 2 ≤ 1 := by
          have := sq_abs t
          nlinarith [abs_nonneg t]
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith

theorem continuous_kernel : Continuous kernel := by
  unfold kernel
  apply Continuous.mul continuous_const
  exact continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) (-1) 1

/-- `K` is integrable on `ℝ`. -/
theorem integrable_kernel : Integrable kernel := by
  refine (integrable_inv_one_add_sq.const_mul 8).mono' continuous_kernel.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs]
  exact abs_kernel_le_inv_one_add_sq t

end Proof
