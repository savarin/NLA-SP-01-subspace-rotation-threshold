/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Speed limit (paper, Lemma 2.2)

A curve `w` on the unit sphere whose velocity is at most `c` turns away from a fixed unit vector
`x` slowly: `f t = Re ⟪x, w t⟫` satisfies `|f'| ≤ c √(1 - f²)`. In words, writing `f = cos θ`,
the angle `θ` between `x` and `w t` grows at speed at most `c`.
-/

@[expose] public section

namespace Proof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Speed limit.** -/
theorem speed_limit {w w' : ℝ → E} {x : E} {c : ℝ} (hx : ‖x‖ = 1) (hw : ∀ t, ‖w t‖ = 1)
    (hderiv : ∀ t, HasDerivAt w (w' t) t) (hspeed : ∀ t, ‖w' t‖ ≤ c) (t : ℝ) :
    HasDerivAt (fun s => (inner ℂ x (w s)).re) (inner ℂ x (w' t)).re t ∧
      |(inner ℂ x (w' t)).re| ≤ c * Real.sqrt (1 - (inner ℂ x (w t)).re ^ 2) := by
  have hin : HasDerivAt (fun s => inner ℂ x (w s)) (inner ℂ x (w' t)) t := by
    simpa using (hasDerivAt_const t x).inner ℂ (hderiv t)
  have reD : ∀ {g : ℝ → ℂ} {g' : ℂ}, HasDerivAt g g' t →
      HasDerivAt (fun s => (g s).re) g'.re t := fun h =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h
  refine ⟨reD hin, ?_⟩
  · -- the velocity is perpendicular to the position: `Re ⟪w, w'⟫ = 0`
    have hn := reD ((hderiv t).inner ℂ (hderiv t))
    have hconst : (fun s => (inner ℂ (w s) (w s)).re) = fun _ => (1 : ℝ) := funext fun s => by
      have h := inner_self_eq_norm_sq (𝕜 := ℂ) (w s)
      rw [RCLike.re_to_complex, hw s] at h
      simpa using h
    rw [hconst] at hn
    have h0 := ((hasDerivAt_const t (1 : ℝ)).unique hn).symm
    have hsymm : (inner ℂ (w' t) (w t)).re = (inner ℂ (w t) (w' t)).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have hre0 : (inner ℂ (w t) (w' t)).re = 0 := by
      rw [Complex.add_re, hsymm] at h0
      linarith
    set f := (inner ℂ x (w t)).re with hf
    -- so `f' = Re ⟪x - f w, w'⟫`, and `‖x - f w‖² = 1 - f²`
    have hsplit : (inner ℂ x (w' t)).re = (inner ℂ (x - (f : ℂ) • w t) (w' t)).re := by
      rw [inner_sub_left, inner_smul_left, Complex.sub_re, Complex.mul_re, hre0]
      simp
    have hnorm : ‖x - (f : ℂ) • w t‖ ^ 2 = 1 - f ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, norm_smul, hx, hw t, RCLike.re_to_complex,
        Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.norm_real,
        Real.norm_eq_abs, mul_one, sq_abs, ← hf]
      ring
    have hnormeq : ‖x - (f : ℂ) • w t‖ = Real.sqrt (1 - f ^ 2) := by
      rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
    rw [hsplit]
    calc |(inner ℂ (x - (f : ℂ) • w t) (w' t)).re|
        ≤ ‖inner ℂ (x - (f : ℂ) • w t) (w' t)‖ := Complex.abs_re_le_norm _
      _ ≤ ‖x - (f : ℂ) • w t‖ * ‖w' t‖ := norm_inner_le_norm _ _
      _ ≤ Real.sqrt (1 - f ^ 2) * c := by
        rw [hnormeq]
        exact mul_le_mul_of_nonneg_left (hspeed t) (Real.sqrt_nonneg _)
      _ = c * Real.sqrt (1 - f ^ 2) := mul_comm _ _

end Proof
