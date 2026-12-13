/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Kernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Positive score (paper, Lemma 2.3)

If `f` stays in `[-1, 1]`, obeys the speed limit `|f'| ≤ c √(1 - f²)` with `c ≤ 1`, and
`1 - f(t) ≤ c² t² / 2`, then `∫ K f ≥ (1 - c²) κ` with `κ = ½ ∫ (sin t / t)²` (which is `π / 2`;
the theorem only needs `κ > 0`, proved in `sinc_sq_integral_pos`).

The paper integrates by parts on `|t| ≥ ε` and lets `ε → 0`. Here the same identity comes with no
limit at `0`: the difference of the two integrands is the derivative of
`G(t) = f(t) sin t / t² - 1/t`, which extends continuously to `G(0) = 0`.
-/

@[expose] public section

namespace Proof

open Real MeasureTheory Filter Topology

/-! ### The pointwise bound (paper, (2.1)) -/

/-- `(1 - c²) sin² t / 2 ≤ 1 - u cos t + w sin t` whenever `|u| ≤ 1` and `|w| ≤ c √(1 - u²)`. -/
theorem score_pointwise {u w t c : ℝ} (hu : |u| ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hw : |w| ≤ c * Real.sqrt (1 - u ^ 2)) :
    (1 - c ^ 2) * sin t ^ 2 / 2 ≤ 1 - u * cos t + w * sin t := by
  set s := Real.sqrt (1 - u ^ 2) with hs_def
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [abs_nonneg u, sq_abs u]
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - u ^ 2 := Real.sq_sqrt (by linarith)
  have hsc := sin_sq_add_cos_sq t
  have habs : |sin t| ^ 2 = sin t ^ 2 := sq_abs _
  have h1 : -(w * sin t) ≤ c * s * |sin t| := by
    calc -(w * sin t) ≤ |w * sin t| := neg_le_abs _
      _ = |w| * |sin t| := abs_mul _ _
      _ ≤ c * s * |sin t| := by gcongr
  set X := u * cos t + c * s * |sin t| with hX_def
  set y := (1 - c ^ 2) * sin t ^ 2 with hy_def
  have hc2 : c ^ 2 ≤ 1 := by nlinarith
  have hsin2 : sin t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (cos t)]
  have hy0 : 0 ≤ y := mul_nonneg (by linarith) (sq_nonneg _)
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (sin t)]
  have hkey : X ^ 2 + (u * (c * |sin t|) - s * cos t) ^ 2 =
      (u ^ 2 + s ^ 2) * (cos t ^ 2 + c ^ 2 * |sin t| ^ 2) := by ring
  have hX2 : X ^ 2 ≤ 1 - y := by
    have h2 : (u ^ 2 + s ^ 2) * (cos t ^ 2 + c ^ 2 * |sin t| ^ 2) = 1 - y := by
      rw [hs2, habs, hy_def]
      nlinarith
    nlinarith [sq_nonneg (u * (c * |sin t|) - s * cos t)]
  have hX : X ≤ 1 - y / 2 := by
    have h3 : 0 ≤ 1 - y / 2 := by linarith
    calc X ≤ |X| := le_abs_self X
      _ = Real.sqrt (X ^ 2) := (Real.sqrt_sq_eq_abs X).symm
      _ ≤ Real.sqrt ((1 - y / 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = 1 - y / 2 := Real.sqrt_sq h3
  linarith

/-! ### Bounds used for integrability -/

/-- From the speed limit and `1 - u ≤ c² t² / 2`: `|w| ≤ c² |t|`. -/
theorem abs_deriv_le {u w c t : ℝ} (hc0 : 0 ≤ c) (hu : |u| ≤ 1)
    (hw : |w| ≤ c * Real.sqrt (1 - u ^ 2)) (hnear : 1 - u ≤ c ^ 2 * t ^ 2 / 2) :
    |w| ≤ c ^ 2 * |t| := by
  have hu1 : u ≤ 1 := (abs_le.mp hu).2
  have hu2 : -1 ≤ u := (abs_le.mp hu).1
  have h1 : 1 - u ^ 2 ≤ (c * t) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (show 1 + u ≤ 2 by linarith)
      (show 0 ≤ 1 - u by linarith)]
  have h2 : Real.sqrt (1 - u ^ 2) ≤ c * |t| := by
    calc Real.sqrt (1 - u ^ 2) ≤ Real.sqrt ((c * t) ^ 2) := Real.sqrt_le_sqrt h1
      _ = |c * t| := Real.sqrt_sq_eq_abs _
      _ = c * |t| := by rw [abs_mul, abs_of_nonneg hc0]
  calc |w| ≤ c * Real.sqrt (1 - u ^ 2) := hw
    _ ≤ c * (c * |t|) := by gcongr
    _ = c ^ 2 * |t| := by ring

/-- `|w| ≤ 1` under the speed limit with `c ≤ 1`. -/
theorem abs_deriv_le_one {u w c : ℝ} (hc1 : c ≤ 1)
    (hw : |w| ≤ c * Real.sqrt (1 - u ^ 2)) : |w| ≤ 1 := by
  have h1 : Real.sqrt (1 - u ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg u]
  calc |w| ≤ c * Real.sqrt (1 - u ^ 2) := hw
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := by ring

/-- The integrand of the score's second form is bounded by `6 / (1 + t²)`. -/
theorem abs_score_integrand_le {u w c t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : |u| ≤ 1)
    (hw : |w| ≤ c * Real.sqrt (1 - u ^ 2)) (hnear : 1 - u ≤ c ^ 2 * t ^ 2 / 2) :
    |(1 - u * cos t + w * sin t) / t ^ 2| ≤ 6 * (1 + t ^ 2)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht2 : 0 < t ^ 2 := by positivity
  have hu1 : u ≤ 1 := (abs_le.mp hu).2
  have hu2 : -1 ≤ u := (abs_le.mp hu).1
  have hw1 := abs_deriv_le_one hc1 hw
  rw [abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
  rcases le_or_gt |t| 1 with hle | hgt
  · -- small t: the numerator is at most 2 t²
    have hwt := abs_deriv_le hc0 hu hw hnear
    have hcos1 : 1 - t ^ 2 / 2 ≤ cos t := one_sub_sq_div_two_le_cos
    have hcos2 : cos t ≤ 1 := cos_le_one t
    have hsin : |sin t| ≤ |t| := abs_sin_le_abs
    have htt : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    have hnum : |1 - u * cos t + w * sin t| ≤ 2 * t ^ 2 := by
      have e : 1 - u * cos t + w * sin t = (1 - u) + u * (1 - cos t) + w * sin t := by ring
      rw [e]
      have a1 : |1 - u| ≤ t ^ 2 / 2 := by
        rw [abs_of_nonneg (by linarith)]
        nlinarith
      have a2 : |u * (1 - cos t)| ≤ t ^ 2 / 2 := by
        rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - cos t)]
        calc |u| * (1 - cos t) ≤ 1 * (1 - cos t) := by gcongr
          _ ≤ t ^ 2 / 2 := by linarith
      have a3 : |w * sin t| ≤ t ^ 2 := by
        rw [abs_mul]
        calc |w| * |sin t| ≤ (c ^ 2 * |t|) * |t| := by gcongr
          _ ≤ 1 * |t| * |t| := by gcongr
          _ = t ^ 2 := by rw [one_mul, ← sq, sq_abs]
      calc |1 - u + u * (1 - cos t) + w * sin t|
          ≤ |1 - u| + |u * (1 - cos t)| + |w * sin t| := abs_add_three _ _ _
        _ ≤ t ^ 2 / 2 + t ^ 2 / 2 + t ^ 2 := by gcongr
        _ = 2 * t ^ 2 := by ring
    have hbd : 2 * t ^ 2 ≤ 6 * (1 + t ^ 2)⁻¹ * t ^ 2 := by
      have : 2 ≤ 6 * (1 + t ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
        nlinarith
      nlinarith
    linarith
  · -- large t: the numerator is at most 3
    have htt : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have hnum : |1 - u * cos t + w * sin t| ≤ 3 := by
      have b1 : |u * cos t| ≤ 1 := by
        rw [abs_mul]
        calc |u| * |cos t| ≤ 1 * 1 := by gcongr; exact abs_cos_le_one t
          _ = 1 := by ring
      have b2 : |w * sin t| ≤ 1 := by
        rw [abs_mul]
        calc |w| * |sin t| ≤ 1 * 1 := by gcongr; exact abs_sin_le_one t
          _ = 1 := by ring
      calc |1 - u * cos t + w * sin t| ≤ |(1 : ℝ)| + |u * cos t| + |w * sin t| := by
            have e : 1 - u * cos t + w * sin t = 1 + -(u * cos t) + w * sin t := by ring
            rw [e]
            calc |1 + -(u * cos t) + w * sin t| ≤ |(1 : ℝ)| + |-(u * cos t)| + |w * sin t| :=
                  abs_add_three _ _ _
              _ = |(1 : ℝ)| + |u * cos t| + |w * sin t| := by rw [abs_neg]
        _ ≤ 1 + 1 + 1 := by rw [abs_one]; gcongr
        _ = 3 := by ring
    have hbd : 3 ≤ 6 * (1 + t ^ 2)⁻¹ * t ^ 2 := by
      rw [mul_comm 6, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-! ### `(sin t / t)²` -/

theorem sinc_sq_le (t : ℝ) : (sin t / t) ^ 2 ≤ 2 * (1 + t ^ 2)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have ht2 : 0 < t ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ ht2]
  rcases le_or_gt |t| 1 with hle | hgt
  · have h1 : sin t ^ 2 ≤ t ^ 2 := by
      have := abs_sin_le_abs (x := t)
      nlinarith [abs_nonneg (sin t), sq_abs (sin t), sq_abs t]
    have htt : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have : 1 ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  · have htt : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
    have h1 : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
    have : 1 ≤ 2 * (1 + t ^ 2)⁻¹ * t ^ 2 := by
      rw [mul_comm 2, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      nlinarith
    linarith

theorem measurable_sinc_sq : Measurable fun t : ℝ => (sin t / t) ^ 2 :=
  ((continuous_sin.measurable.div measurable_id).pow_const 2)

theorem integrable_sinc_sq : Integrable fun t : ℝ => (sin t / t) ^ 2 :=
  (integrable_inv_one_add_sq.const_mul 2).mono' measurable_sinc_sq.aestronglyMeasurable
    (Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sinc_sq_le t)

/-- The constant of the score is positive. -/
theorem sinc_sq_integral_pos : 0 < ∫ t, (sin t / t) ^ 2 := by
  rw [integral_pos_iff_support_of_nonneg (fun t => sq_nonneg _) integrable_sinc_sq]
  have hsub : Set.Ioo 0 π ⊆ Function.support fun t : ℝ => (sin t / t) ^ 2 := by
    intro t ht
    have hs : 0 < sin t := sin_pos_of_pos_of_lt_pi ht.1 ht.2
    simp only [Function.mem_support]
    exact pow_ne_zero 2 (div_ne_zero hs.ne' ht.1.ne')
  calc (0 : ENNReal) < volume (Set.Ioo 0 π) := by
        rw [Real.volume_Ioo]
        simp [pi_pos]
    _ ≤ _ := measure_mono hsub

/-! ### The exact derivative -/

/-- `G(t) = f(t) sin t / t² - 1/t`, extended by `G(0) = 0`. -/
noncomputable def scoreAntideriv (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else f t * sin t / t ^ 2 - t⁻¹

/-- The second form of the score's integrand, `(1 - f cos t + f' sin t) / t²`. -/
noncomputable def scoreIntegrand (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - f t * cos t + f' t * sin t) / t ^ 2

/-- Away from `0`, `G' = (1 - f cos t + f' sin t) / t² - K f`. -/
theorem hasDerivAt_scoreAntideriv {f f' : ℝ → ℝ} (hderiv : ∀ t, HasDerivAt f (f' t) t)
    {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (scoreAntideriv f) (scoreIntegrand f f' t - kernel t * f t) t := by
  have hG : scoreAntideriv f =ᶠ[𝓝 t] fun s => f s * sin s / s ^ 2 - s⁻¹ := by
    filter_upwards [eventually_ne_nhds ht] with s hs
    simp [scoreAntideriv, hs]
  have h1 := ((hderiv t).mul (hasDerivAt_sin t)).div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht)
  have h3 := h1.sub (hasDerivAt_inv ht)
  refine (h3.congr_of_eventuallyEq hG).congr_deriv ?_
  rw [kernel_eq ht, scoreIntegrand]
  simp only [Pi.mul_apply]
  field_simp
  ring

/-- Near `0`, `|G(t)| ≤ (c²/2 + 1) |t|`. -/
theorem abs_scoreAntideriv_le {f : ℝ → ℝ} {c : ℝ} (hbound : ∀ t, |f t| ≤ 1)
    (hnear : ∀ t, 1 - f t ≤ c ^ 2 * t ^ 2 / 2) {t : ℝ} (ht : |t| ≤ 1) :
    |scoreAntideriv f t| ≤ (c ^ 2 / 2 + 1) * |t| := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp [scoreAntideriv]
  have ht2 : 0 < t ^ 2 := by positivity
  have e : scoreAntideriv f t = ((f t - 1) * sin t + (sin t - t)) / t ^ 2 := by
    simp only [scoreAntideriv, ht0, ↓reduceIte]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
  have hf1 : |f t - 1| ≤ c ^ 2 * t ^ 2 / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [(abs_le.mp (hbound t)).2])]
    exact hnear t
  have hsin : |sin t| ≤ |t| := abs_sin_le_abs
  have hsin3 : |sin t - t| ≤ |t| ^ 3 := by
    have hb := sin_bound ht
    have e2 : sin t - t = (sin t - (t - t ^ 3 / 6)) - t ^ 3 / 6 := by ring
    have h5 : |t| ^ 5 ≤ |t| ^ 3 := by
      have : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
      nlinarith [pow_nonneg (abs_nonneg t) 3]
    calc |sin t - t| ≤ |sin t - (t - t ^ 3 / 6)| + |t ^ 3 / 6| := by
          rw [e2]; exact abs_sub _ _
      _ ≤ |t| ^ 5 / 100 + |t| ^ 3 / 6 := by
          rw [abs_div, abs_pow]; norm_num; linarith
      _ ≤ |t| ^ 3 := by nlinarith [pow_nonneg (abs_nonneg t) 3]
  have habs2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
  calc |(f t - 1) * sin t + (sin t - t)| ≤ |f t - 1| * |sin t| + |sin t - t| := by
        calc |(f t - 1) * sin t + (sin t - t)| ≤ |(f t - 1) * sin t| + |sin t - t| :=
              abs_add_le _ _
          _ = |f t - 1| * |sin t| + |sin t - t| := by rw [abs_mul]
    _ ≤ (c ^ 2 * t ^ 2 / 2) * |t| + |t| ^ 3 := by gcongr
    _ = (c ^ 2 / 2 + 1) * |t| * t ^ 2 := by rw [habs2]; ring

/-- Far out, `|G(t)| ≤ 2 / |t|`. -/
theorem abs_scoreAntideriv_le_of_one_le {f : ℝ → ℝ} (hbound : ∀ t, |f t| ≤ 1) {t : ℝ}
    (ht : 1 ≤ |t|) : |scoreAntideriv f t| ≤ 2 / |t| := by
  have ht0 : t ≠ 0 := by
    intro h; rw [h, abs_zero] at ht; norm_num at ht
  have hpos : 0 < |t| := abs_pos.mpr ht0
  simp only [scoreAntideriv, ht0, ↓reduceIte]
  have h1 : |f t * sin t / t ^ 2| ≤ 1 / |t| := by
    rw [abs_div, abs_mul, abs_pow, div_le_div_iff₀ (by positivity) hpos]
    have := hbound t
    have := abs_sin_le_one t
    have : |t| ≤ |t| ^ 2 := by nlinarith
    calc |f t| * |sin t| * |t| ≤ 1 * 1 * |t| := by gcongr
      _ ≤ 1 * |t| ^ 2 := by linarith
  calc |f t * sin t / t ^ 2 - t⁻¹| ≤ |f t * sin t / t ^ 2| + |t⁻¹| := abs_sub _ _
    _ ≤ 1 / |t| + 1 / |t| := by rw [abs_inv, ← one_div]; gcongr
    _ = 2 / |t| := by ring

theorem continuous_scoreAntideriv {f f' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hbound : ∀ t, |f t| ≤ 1)
    (hnear : ∀ t, 1 - f t ≤ c ^ 2 * t ^ 2 / 2) : Continuous (scoreAntideriv f) := by
  rw [continuous_iff_continuousAt]
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · rw [ContinuousAt, show scoreAntideriv f 0 = 0 by simp [scoreAntideriv]]
    have hlim : Tendsto (fun s : ℝ => (c ^ 2 / 2 + 1) * |s|) (𝓝 0) (𝓝 0) := by
      have habs : Tendsto (fun s : ℝ => |s|) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_abs.tendsto (0 : ℝ))
      simpa using habs.const_mul (c ^ 2 / 2 + 1)
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with s hs
    rw [Real.norm_eq_abs]
    exact abs_scoreAntideriv_le hbound hnear (by simpa [Real.dist_eq] using hs)
  · exact (hasDerivAt_scoreAntideriv hderiv ht).continuousAt

/-- **Positive score.** -/
theorem score_lower_bound {f f' : ℝ → ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hderiv : ∀ t, HasDerivAt f (f' t) t) (hbound : ∀ t, |f t| ≤ 1)
    (hspeed : ∀ t, |f' t| ≤ c * Real.sqrt (1 - f t ^ 2))
    (hnear : ∀ t, 1 - f t ≤ c ^ 2 * t ^ 2 / 2) :
    (1 - c ^ 2) * ((∫ t, (Real.sin t / t) ^ 2) / 2) ≤ ∫ t, kernel t * f t := by
  have hcont_f : Continuous f :=
    continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have hmeas_f' : Measurable f' := by
    have : f' = deriv f := funext fun t => (hderiv t).deriv.symm
    rw [this]
    exact measurable_deriv f
  have hh_int : Integrable (scoreIntegrand f f') := by
    refine (integrable_inv_one_add_sq.const_mul 6).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (((measurable_const.sub (hcont_f.measurable.mul continuous_cos.measurable)).add
        (hmeas_f'.mul continuous_sin.measurable)).div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      exact abs_score_integrand_le hc0 hc1 (hbound t) (hspeed t) (hnear t)
  have hKf_int : Integrable fun t => kernel t * f t := by
    refine (integrable_inv_one_add_sq.const_mul 8).mono'
      (continuous_kernel.mul hcont_f).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |kernel t| * |f t| ≤ |kernel t| * 1 := by gcongr; exact hbound t
      _ ≤ 8 * (1 + t ^ 2)⁻¹ := by rw [mul_one]; exact abs_kernel_le_inv_one_add_sq t
  have hD_int : Integrable fun t => scoreIntegrand f f' t - kernel t * f t := hh_int.sub hKf_int
  have hcontG := continuous_scoreAntideriv hderiv hbound hnear
  have hftc : ∀ R, 0 < R → ∫ t in (-R)..R, (scoreIntegrand f f' t - kernel t * f t) =
      scoreAntideriv f R - scoreAntideriv f (-R) := by
    intro R hR
    have h1 : ∫ t in (0 : ℝ)..R, (scoreIntegrand f f' t - kernel t * f t) =
        scoreAntideriv f R - scoreAntideriv f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hcontG.continuousOn
        (fun x hx => hasDerivAt_scoreAntideriv hderiv (ne_of_gt hx.1)) hD_int.intervalIntegrable
    have h2 : ∫ t in (-R)..0, (scoreIntegrand f f' t - kernel t * f t) =
        scoreAntideriv f 0 - scoreAntideriv f (-R) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcontG.continuousOn
        (fun x hx => hasDerivAt_scoreAntideriv hderiv (ne_of_lt hx.2)) hD_int.intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hD_int.intervalIntegrable
      hD_int.intervalIntegrable, h1, h2]
    ring
  have hlim1 : Tendsto (fun R => ∫ t in (-R)..R, (scoreIntegrand f f' t - kernel t * f t))
      atTop (𝓝 (∫ t, (scoreIntegrand f f' t - kernel t * f t))) :=
    intervalIntegral_tendsto_integral hD_int tendsto_neg_atTop_atBot tendsto_id
  have hlim2 : Tendsto (fun R => scoreAntideriv f R - scoreAntideriv f (-R)) atTop (𝓝 0) := by
    have hb : ∀ᶠ R in atTop, ‖scoreAntideriv f R - scoreAntideriv f (-R)‖ ≤ 4 * R⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with R hR
      have hRpos : 0 < R := by linarith
      have a1 := abs_scoreAntideriv_le_of_one_le hbound (t := R)
        (by rw [abs_of_pos hRpos]; exact hR)
      have a2 := abs_scoreAntideriv_le_of_one_le hbound (t := -R)
        (by rw [abs_neg, abs_of_pos hRpos]; exact hR)
      rw [abs_neg, abs_of_pos hRpos] at a2
      rw [abs_of_pos hRpos] at a1
      rw [Real.norm_eq_abs]
      calc |scoreAntideriv f R - scoreAntideriv f (-R)|
          ≤ |scoreAntideriv f R| + |scoreAntideriv f (-R)| := abs_sub _ _
        _ ≤ 2 / R + 2 / R := add_le_add a1 a2
        _ = 4 * R⁻¹ := by ring
    exact squeeze_zero_norm' hb (by simpa using tendsto_inv_atTop_zero.const_mul (4 : ℝ))
  have hzero : ∫ t, (scoreIntegrand f f' t - kernel t * f t) = 0 := by
    refine tendsto_nhds_unique (hlim1.congr' ?_) hlim2
    filter_upwards [eventually_gt_atTop 0] with R hR
    exact hftc R hR
  have heq : ∫ t, kernel t * f t = ∫ t, scoreIntegrand f f' t := by
    rw [integral_sub hh_int hKf_int] at hzero
    linarith
  rw [heq]
  have hp_int : Integrable fun t => (1 - c ^ 2) * (sin t / t) ^ 2 / 2 :=
    (integrable_sinc_sq.const_mul (1 - c ^ 2)).div_const 2
  calc (1 - c ^ 2) * ((∫ t, (sin t / t) ^ 2) / 2)
      = ∫ t, (1 - c ^ 2) * (sin t / t) ^ 2 / 2 := by
        rw [integral_div, integral_const_mul]
        ring
    _ ≤ ∫ t, scoreIntegrand f f' t := by
        refine integral_mono hp_int hh_int fun t => ?_
        rcases eq_or_ne t 0 with rfl | ht
        · simp [scoreIntegrand]
        · have hpt := score_pointwise (t := t) (hbound t) hc0 hc1 (hspeed t)
          have ht2 : 0 < t ^ 2 := by positivity
          have e : (1 - c ^ 2) * (sin t / t) ^ 2 / 2 = ((1 - c ^ 2) * sin t ^ 2 / 2) / t ^ 2 := by
            field_simp
          rw [e, scoreIntegrand]
          exact div_le_div_of_nonneg_right hpt ht2.le

end Proof
