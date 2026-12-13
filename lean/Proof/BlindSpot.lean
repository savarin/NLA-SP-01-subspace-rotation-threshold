/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Kernel
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Blind spot (paper, Lemma 2.4)

`K` is the Fourier transform of `g(s) = ½ max(1 - s², 0)`: in Mathlib's convention
`𝓕 g w = K(2π w)`. Fourier inversion then gives `∫ K(t) e^{itξ} dt = 2π g(ξ)`, which vanishes
for `|ξ| ≥ 1`, endpoints included. So the score cannot see a pair of eigenvalues, one of `A` and
one of `A + V`, that are at least `a` apart.
-/

@[expose] public section

namespace Proof

open Real MeasureTheory intervalIntegral FourierTransform

/-- The function whose Fourier transform is the kernel: `g(s) = ½ max(1 - s², 0)`. -/
noncomputable def kernelSource (s : ℝ) : ℂ :=
  ((1 / 2 * max (1 - s ^ 2) 0 : ℝ) : ℂ)

theorem continuous_kernelSource : Continuous kernelSource := by
  unfold kernelSource
  fun_prop

theorem kernelSource_eq_zero {s : ℝ} (hs : 1 ≤ |s|) : kernelSource s = 0 := by
  have h : 1 - s ^ 2 ≤ 0 := by nlinarith [sq_abs s, abs_nonneg s]
  simp [kernelSource, max_eq_right h]

theorem kernelSource_eq_of_mem {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    kernelSource s = ((1 / 2 * (1 - s ^ 2) : ℝ) : ℂ) := by
  have h : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  simp [kernelSource, max_eq_left h]

theorem integrable_kernelSource : Integrable kernelSource := by
  refine continuous_kernelSource.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 1))
      fun s hs => kernelSource_eq_zero ?_)
  simp only [Set.mem_Icc, not_and_or, not_le] at hs
  rcases hs with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

/-- The sine part vanishes: `(1 - s²) sin(a s)` is odd. -/
theorem integral_one_sub_sq_mul_sin (a : ℝ) :
    ∫ s in (-1 : ℝ)..1, (1 - s ^ 2) * sin (a * s) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
    (fun s => (1 - s ^ 2) * sin (a * s))
  simp only [neg_neg, neg_sq, mul_neg, sin_neg, intervalIntegral.integral_neg] at h
  linarith

/-- `𝓕 g w = K(2π w)`. -/
theorem fourier_kernelSource (w : ℝ) : 𝓕 kernelSource w = (kernel (2 * π * w) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hzero : ∀ v, v ∉ Set.Icc (-1 : ℝ) 1 →
      Complex.exp (↑(-2 * π * v * w) * Complex.I) • kernelSource v = 0 := by
    intro v hv
    simp only [Set.mem_Icc, not_and_or, not_le] at hv
    rw [kernelSource_eq_zero, smul_zero]
    rcases hv with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  have hcongr : ∀ v ∈ Set.uIcc (-1 : ℝ) 1,
      Complex.exp (↑(-2 * π * v * w) * Complex.I) • kernelSource v =
        ((1 / 2 * ((1 - v ^ 2) * cos (2 * π * w * v)) : ℝ) : ℂ) -
          ((1 / 2 * ((1 - v ^ 2) * sin (2 * π * w * v)) : ℝ) : ℂ) * Complex.I := by
    intro v hv
    rw [Set.uIcc_of_le (by norm_num)] at hv
    rw [kernelSource_eq_of_mem hv, smul_eq_mul, Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1 : -2 * π * v * w = -(2 * π * w * v) := by ring
    rw [h1, cos_neg, sin_neg]
    push_cast
    ring
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_one_sub_sq_mul_sin]
  · simp [kernel]
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

theorem integrable_fourier_kernelSource : Integrable (𝓕 kernelSource) := by
  have h : 𝓕 kernelSource = fun w => (kernel (2 * π * w) : ℂ) := funext fourier_kernelSource
  rw [h]
  exact (integrable_kernel.comp_mul_left' (by positivity : (2 * π : ℝ) ≠ 0)).ofReal

theorem fourierInv_fourier_kernelSource : 𝓕⁻ (𝓕 kernelSource) = kernelSource :=
  continuous_kernelSource.fourierInv_fourier_eq integrable_kernelSource
    integrable_fourier_kernelSource

/-- **Blind spot.** The kernel's Fourier transform vanishes at every `|ξ| ≥ 1`. -/
theorem kernel_fourier_eq_zero {ξ : ℝ} (hξ : 1 ≤ |ξ|) :
    ∫ t, (kernel t : ℂ) * Complex.exp (t * ξ * Complex.I) = 0 := by
  have hscaled : ∫ w : ℝ, (kernel (2 * π * w) : ℂ) * Complex.exp (↑(2 * π * w) * ξ * Complex.I) =
      kernelSource ξ := by
    have hinv := congrFun fourierInv_fourier_kernelSource ξ
    rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
    congr 1
    ext w
    rw [fourier_kernelSource, smul_eq_mul]
    push_cast
    ring_nf
  have hsub := Measure.integral_comp_mul_left
    (fun t : ℝ => (kernel t : ℂ) * Complex.exp (t * ξ * Complex.I)) (2 * π)
  rw [hscaled, kernelSource_eq_zero hξ] at hsub
  have hne : |(2 * π)⁻¹| ≠ 0 := by positivity
  exact (smul_eq_zero.mp hsub.symm).resolve_left hne

end Proof
