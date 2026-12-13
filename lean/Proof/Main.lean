/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.SmallMoves
public import Proof.SpeedLimit
public import Proof.Score
public import Proof.BlindSpot

/-!
# The theorem (paper, proof of Theorem 1.2)

Take a unit vector `x` in the range of `P` and compute its score in two ways. Speed limit and
positive score give a lower bound `(1 - c²) κ` with `c = ‖V‖ / (d - ‖V‖) < 1`. Small moves and the
blind spot show the part of `x` outside the range of `Q` contributes nothing, so the score is at
most `∫ |K| · ‖Q x‖`. Hence `‖Q x‖ ≥ γ > 0`, likewise with `σ` and `τ` swapped, and
`‖P - Q‖ ≤ √(1 - γ²) < 1`.

For matrices everything is written in the two eigenbases: `e^{isM}` is `evo`, the drift
`U(t) = e^{-itA/a} e^{itB/a}` is `drift`, and `P`, `Q` act on coefficients by `0` or `1`
(`inner_spectralProjection`). The lower bound is `score_drift`, the vanishing part
`integral_kernel_drift_eq_zero`, and one side of the theorem `visible_bound`; `half_gap_aux`
assembles them.
-/

@[expose] public section

namespace Proof

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

theorem inner_basis_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) (c : ι → ℂ) (i : ι) :
    inner ℂ (b i) (∑ j, c j • b j) = c i := by
  classical
  simp [inner_sum, inner_smul_right, b.inner_eq_ite]

theorem inner_apply_eigen {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) (χ : ι → ℂ)
    (hT : ∀ k, T (b k) = χ k • b k) (j : ι) (z : E) :
    inner ℂ (b j) (T z) = χ j * inner ℂ (b j) z := by
  conv_lhs => rw [← b.sum_repr' z]
  rw [map_sum]
  simp_rw [map_smul, hT, smul_smul]
  rw [inner_basis_sum b (fun k => inner ℂ (b k) z * χ k) j]
  ring

open scoped Classical in
theorem spectralProjection_eigenvector (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (j : Fin n) :
    toEuclideanLin (spectralProjection M hM S) (hM.eigenvectorBasis j) =
      (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) • hM.eigenvectorBasis j := by
  change WithLp.toLp 2 (spectralProjection M hM S *ᵥ WithLp.ofLp (hM.eigenvectorBasis j)) = _
  rw [spectralProjection, ← mulVec_mulVec, ← mulVec_mulVec,
    IsHermitian.star_eigenvectorUnitary_mulVec, diagonal_mulVec_single, mul_one,
    show (Pi.single j (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) : Fin n → ℂ) =
      (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) • Pi.single j 1 by
        rw [← Pi.single_smul, smul_eq_mul, mul_one],
    mulVec_smul, IsHermitian.eigenvectorUnitary_mulVec, WithLp.toLp_smul, WithLp.toLp_ofLp]

open scoped Classical in
theorem inner_spectralProjection (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (S : Set ℝ) (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (hM.eigenvectorBasis j) (toEuclideanLin (spectralProjection M hM S) z) =
      (if hM.eigenvalues j ∈ S then (1 : ℂ) else 0) * inner ℂ (hM.eigenvectorBasis j) z :=
  inner_apply_eigen hM.eigenvectorBasis _ _ (spectralProjection_eigenvector M hM S) j z

theorem inner_eigen (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (j : Fin n) (z : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (hM.eigenvectorBasis j) (toEuclideanLin M z) =
      (hM.eigenvalues j : ℂ) * inner ℂ (hM.eigenvectorBasis j) z :=
  inner_apply_eigen hM.eigenvectorBasis _ _ (toEuclideanLin_eigenvectorBasis hM) j z

theorem ext_basis {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : OrthonormalBasis ι ℂ E) {x y : E} (h : ∀ i, inner ℂ (b i) x = inner ℂ (b i) y) :
    x = y := by
  rw [← b.sum_repr' x, ← b.sum_repr' y]
  simp_rw [h]

/-! ### The unitary groups `e^{isM}`, through eigenbases -/

/-- `e^{isM}` for a Hermitian matrix `M`, acting on Euclidean space through its eigenbasis. -/
noncomputable def evo {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) (s : ℝ)
    (z : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  ∑ j, (Complex.exp (↑(s * hM.eigenvalues j) * Complex.I) * inner ℂ (hM.eigenvectorBasis j) z) •
    hM.eigenvectorBasis j

section Evo

variable {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian)

theorem inner_evo (s : ℝ) (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    inner ℂ (hM.eigenvectorBasis j) (evo hM s z) =
      Complex.exp (↑(s * hM.eigenvalues j) * Complex.I) * inner ℂ (hM.eigenvectorBasis j) z :=
  inner_basis_sum _ _ j

theorem evo_add (s : ℝ) (y z : EuclideanSpace ℂ (Fin n)) :
    evo hM s (y + z) = evo hM s y + evo hM s z :=
  ext_basis hM.eigenvectorBasis fun j => by simp only [inner_add_right, inner_evo]; ring

theorem evo_sub (s : ℝ) (y z : EuclideanSpace ℂ (Fin n)) :
    evo hM s (y - z) = evo hM s y - evo hM s z :=
  ext_basis hM.eigenvectorBasis fun j => by simp only [inner_sub_right, inner_evo]; ring

theorem evo_zero (z : EuclideanSpace ℂ (Fin n)) : evo hM 0 z = z := by
  simp only [evo, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  exact hM.eigenvectorBasis.sum_repr' z

theorem norm_evo (s : ℝ) (z : EuclideanSpace ℂ (Fin n)) : ‖evo hM s z‖ = ‖z‖ := by
  have h : ‖evo hM s z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [← hM.eigenvectorBasis.sum_sq_norm_inner_right,
      ← hM.eigenvectorBasis.sum_sq_norm_inner_right z]
    simp_rw [inner_evo, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end Evo

/-! ### The drift `U(t) = e^{-itA/a} e^{itB/a}` -/

section Drift

variable {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)

/-- `U(t) y = e^{-itA/a} e^{itB/a} y`. -/
noncomputable def drift (a t : ℝ) (y : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  evo hA (-(t / a)) (evo hB (t / a) y)

theorem inner_evo_other (s : ℝ) (y : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    inner ℂ (hA.eigenvectorBasis j) (evo hB s y) =
      ∑ k, inner ℂ (hA.eigenvectorBasis j) (hB.eigenvectorBasis k) *
        (Complex.exp (↑(s * hB.eigenvalues k) * Complex.I) *
          inner ℂ (hB.eigenvectorBasis k) y) := by
  rw [← hB.eigenvectorBasis.sum_inner_mul_inner (hA.eigenvectorBasis j) (evo hB s y)]
  simp_rw [inner_evo]

theorem exp_drift_split (a t l m : ℝ) :
    Complex.exp (↑t * ↑((m - l) / a) * Complex.I) =
      Complex.exp (↑(-(t / a) * l) * Complex.I) * Complex.exp (↑(t / a * m) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem coeff_drift (a t : ℝ) (y : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    inner ℂ (hA.eigenvectorBasis j) (drift hA hB a t y) =
      ∑ k, Complex.exp (↑t * ↑((hB.eigenvalues k - hA.eigenvalues j) / a) * Complex.I) *
        (inner ℂ (hA.eigenvectorBasis j) (hB.eigenvectorBasis k) *
          inner ℂ (hB.eigenvectorBasis k) y) := by
  rw [drift, inner_evo, inner_evo_other, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [exp_drift_split]
  ring

theorem inner_drift (a t : ℝ) (x y : EuclideanSpace ℂ (Fin n)) :
    inner ℂ x (drift hA hB a t y) =
      ∑ j, ∑ k, Complex.exp (↑t * ↑((hB.eigenvalues k - hA.eigenvalues j) / a) * Complex.I) *
        (inner ℂ x (hA.eigenvectorBasis j) *
          (inner ℂ (hA.eigenvectorBasis j) (hB.eigenvectorBasis k) *
            inner ℂ (hB.eigenvectorBasis k) y)) := by
  rw [← hA.eigenvectorBasis.sum_inner_mul_inner x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_drift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem drift_sub (a t : ℝ) (y z : EuclideanSpace ℂ (Fin n)) :
    drift hA hB a t (y - z) = drift hA hB a t y - drift hA hB a t z := by
  rw [drift, evo_sub, evo_sub]; rfl

theorem drift_zero (a : ℝ) (y : EuclideanSpace ℂ (Fin n)) : drift hA hB a 0 y = y := by
  rw [drift, zero_div, neg_zero, evo_zero, evo_zero]

theorem norm_drift (a t : ℝ) (y : EuclideanSpace ℂ (Fin n)) : ‖drift hA hB a t y‖ = ‖y‖ := by
  rw [drift, norm_evo, norm_evo]

theorem hasDerivAt_exp_mul_I (ξ t : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp (↑t * ↑ξ * Complex.I))
      (↑ξ * Complex.I * Complex.exp (↑t * ↑ξ * Complex.I)) t := by
  have h : HasDerivAt (fun t : ℝ => (↑t * ↑ξ * Complex.I : ℂ)) (↑ξ * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (ξ : ℂ)).mul_const Complex.I
  convert h.cexp using 1
  ring

/-- The velocity: `U'(t) y = (i/a) e^{-itA/a} (B - A) e^{itB/a} y`. -/
theorem hasDerivAt_drift (a t : ℝ) (y : EuclideanSpace ℂ (Fin n)) :
    HasDerivAt (fun t => drift hA hB a t y)
      ((Complex.I / a) • evo hA (-(t / a)) (toEuclideanLin B (evo hB (t / a) y) -
        toEuclideanLin A (evo hB (t / a) y))) t := by
  set D : Fin n → ℂ := fun j => ∑ k, ↑((hB.eigenvalues k - hA.eigenvalues j) / a) * Complex.I *
    Complex.exp (↑t * ↑((hB.eigenvalues k - hA.eigenvalues j) / a) * Complex.I) *
      (inner ℂ (hA.eigenvectorBasis j) (hB.eigenvectorBasis k) *
        inner ℂ (hB.eigenvectorBasis k) y) with hD
  have key : ∀ j, HasDerivAt (fun t => inner ℂ (hA.eigenvectorBasis j) (drift hA hB a t y))
      (D j) t := by
    intro j
    simp_rw [coeff_drift]
    exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_exp_mul_I _ t).mul_const _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => (key j).smul_const (hA.eigenvectorBasis j))
  convert hsum using 1
  · funext t
    exact (hA.eigenvectorBasis.sum_repr' _).symm
  · apply ext_basis hA.eigenvectorBasis
    intro i
    rw [inner_basis_sum, hD]
    rw [inner_smul_right, inner_evo, inner_sub_right, inner_eigen A hA,
      ← hB.eigenvectorBasis.sum_inner_mul_inner (hA.eigenvectorBasis i) (toEuclideanLin B _),
      inner_evo_other]
    simp_rw [inner_eigen B hB, inner_evo]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [exp_drift_split]
    push_cast
    ring

end Drift

/-! ### Integrals against the kernel -/

section Integrals

variable {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)

theorem integrable_kernel_exp (ξ : ℝ) :
    Integrable fun t : ℝ => (kernel t : ℂ) * Complex.exp (↑t * ↑ξ * Complex.I) := by
  refine integrable_kernel.ofReal.mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Continuous fun t : ℝ =>
      Complex.exp (↑t * ↑ξ * Complex.I)).aestronglyMeasurable
  · rw [show (↑t * ↑ξ * Complex.I : ℂ) = ↑(t * ξ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

theorem kernel_mul_inner_drift (a t : ℝ) (x y : EuclideanSpace ℂ (Fin n)) :
    (kernel t : ℂ) * inner ℂ x (drift hA hB a t y) =
      ∑ j, ∑ k, (kernel t : ℂ) *
        Complex.exp (↑t * ↑((hB.eigenvalues k - hA.eigenvalues j) / a) * Complex.I) *
        (inner ℂ x (hA.eigenvectorBasis j) *
          (inner ℂ (hA.eigenvectorBasis j) (hB.eigenvectorBasis k) *
            inner ℂ (hB.eigenvectorBasis k) y)) := by
  rw [inner_drift, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem integrable_kernel_drift (a : ℝ) (x y : EuclideanSpace ℂ (Fin n)) :
    Integrable fun t => (kernel t : ℂ) * inner ℂ x (drift hA hB a t y) := by
  simp_rw [kernel_mul_inner_drift]
  exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (integrable_kernel_exp _).mul_const _

/-- **Blind spot, for matrices.** -/
theorem integral_kernel_drift_eq_zero {a : ℝ} (ha : 0 < a) (x y : EuclideanSpace ℂ (Fin n))
    (h : ∀ j k, inner ℂ x (hA.eigenvectorBasis j) * inner ℂ (hB.eigenvectorBasis k) y ≠ 0 →
      a ≤ |hB.eigenvalues k - hA.eigenvalues j|) :
    ∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t y) = 0 := by
  simp_rw [kernel_mul_inner_drift]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ =>
    (integrable_kernel_exp _).mul_const _]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (integrable_kernel_exp _).mul_const _]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_mul_const]
  by_cases hc : inner ℂ x (hA.eigenvectorBasis j) *
      (inner ℂ (hA.eigenvectorBasis j) (hB.eigenvectorBasis k) *
        inner ℂ (hB.eigenvectorBasis k) y) = 0
  · rw [hc, mul_zero]
  · have hne : inner ℂ x (hA.eigenvectorBasis j) * inner ℂ (hB.eigenvectorBasis k) y ≠ 0 := by
      intro h0
      apply hc
      linear_combination (inner ℂ (hA.eigenvectorBasis j) (hB.eigenvectorBasis k)) * h0
    have hξ : 1 ≤ |(hB.eigenvalues k - hA.eigenvalues j) / a| := by
      rw [abs_div, abs_of_pos ha, le_div_iff₀ ha, one_mul]
      exact h j k hne
    rw [kernel_fourier_eq_zero hξ, zero_mul]

theorem norm_integral_kernel_drift_le (a : ℝ) (x y : EuclideanSpace ℂ (Fin n)) :
    ‖∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t y)‖ ≤
      (∫ t, |kernel t|) * (‖x‖ * ‖y‖) := by
  calc ‖∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t y)‖
      ≤ ∫ t, |kernel t| * (‖x‖ * ‖y‖) := by
        refine norm_integral_le_of_norm_le (integrable_kernel.abs.mul_const _)
          (Filter.Eventually.of_forall fun t => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        calc ‖inner ℂ x (drift hA hB a t y)‖ ≤ ‖x‖ * ‖drift hA hB a t y‖ := norm_inner_le_norm _ _
          _ = ‖x‖ * ‖y‖ := by rw [norm_drift]
    _ = (∫ t, |kernel t|) * (‖x‖ * ‖y‖) := integral_mul_const _ _

/-- **Speed limit and positive score, for the drift.** -/
theorem score_drift {a v : ℝ} (ha : 0 < a) (hv0 : 0 ≤ v) (hva : v ≤ a)
    (hV : ∀ z, ‖toEuclideanLin B z - toEuclideanLin A z‖ ≤ v * ‖z‖)
    {x : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1) :
    (1 - (v / a) ^ 2) * ((∫ t, (Real.sin t / t) ^ 2) / 2) ≤
      ∫ t, kernel t * (inner ℂ x (drift hA hB a t x)).re := by
  set c := v / a with hc
  have hc0 : 0 ≤ c := div_nonneg hv0 ha.le
  have hc1 : c ≤ 1 := (div_le_one ha).mpr hva
  set w := fun t => drift hA hB a t x with hw_def
  set w' := fun t : ℝ => (Complex.I / a) • evo hA (-(t / a))
    (toEuclideanLin B (evo hB (t / a) x) - toEuclideanLin A (evo hB (t / a) x)) with hw'_def
  have hw : ∀ t, ‖w t‖ = 1 := fun t => by rw [hw_def]; simp only; rw [norm_drift, hx]
  have hderiv : ∀ t, HasDerivAt w (w' t) t := fun t => hasDerivAt_drift hA hB a t x
  have hspeed : ∀ t, ‖w' t‖ ≤ c := by
    intro t
    rw [hw'_def]
    simp only
    rw [norm_smul, norm_evo, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ha]
    calc 1 / a * ‖toEuclideanLin B (evo hB (t / a) x) - toEuclideanLin A (evo hB (t / a) x)‖
        ≤ 1 / a * (v * ‖evo hB (t / a) x‖) := by gcongr; exact hV _
      _ = c := by rw [norm_evo, hx, hc]; field_simp
  have hSL := fun t => speed_limit hx hw hderiv hspeed t
  have hbound : ∀ t, |(inner ℂ x (w t)).re| ≤ 1 := fun t =>
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [hx, hw t, one_mul]))
  have hnear : ∀ t, 1 - (inner ℂ x (w t)).re ≤ c ^ 2 * t ^ 2 / 2 := by
    intro t
    have hmv : ‖w t - w 0‖ ≤ c * ‖t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
        (fun s _ => (hderiv s).hasDerivWithinAt) (fun s _ => hspeed s) convex_univ trivial trivial
    have hw0 : w 0 = x := drift_zero hA hB a x
    rw [hw0, sub_zero, Real.norm_eq_abs, ← norm_sub_rev] at hmv
    have hsq : ‖x - w t‖ ^ 2 = 2 - 2 * (inner ℂ x (w t)).re := by
      rw [norm_sub_sq (𝕜 := ℂ), hw t, hx, RCLike.re_to_complex]
      ring
    have h0 : 0 ≤ ‖x - w t‖ := norm_nonneg _
    have h1 : ‖x - w t‖ ^ 2 ≤ (c * |t|) ^ 2 := pow_le_pow_left₀ h0 hmv 2
    rw [mul_pow, sq_abs] at h1
    linarith
  exact score_lower_bound hc0 hc1 (fun t => (hSL t).1) hbound (fun t => (hSL t).2) hnear

/-- **One side of the theorem.** If the part `x - y` of a unit vector `x` is invisible to the
score, then `y` is not small. -/
theorem visible_bound {a v : ℝ} (ha : 0 < a) (hv0 : 0 ≤ v) (hva : v ≤ a)
    (hV : ∀ z, ‖toEuclideanLin B z - toEuclideanLin A z‖ ≤ v * ‖z‖)
    {x y : EuclideanSpace ℂ (Fin n)} (hx : ‖x‖ = 1)
    (hblind : ∀ j k, inner ℂ x (hA.eigenvectorBasis j) *
      inner ℂ (hB.eigenvectorBasis k) (x - y) ≠ 0 → a ≤ |hB.eigenvalues k - hA.eigenvalues j|) :
    (1 - (v / a) ^ 2) * ((∫ t, (Real.sin t / t) ^ 2) / 2) ≤ (∫ t, |kernel t|) * ‖y‖ := by
  have hs := score_drift hA hB ha hv0 hva hV hx
  have h1 : ∫ t, kernel t * (inner ℂ x (drift hA hB a t x)).re =
      (∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t x)).re := by
    rw [← RCLike.re_to_complex, ← integral_re (integrable_kernel_drift hA hB a x x)]
    congr 1
    funext t
    rw [RCLike.re_to_complex, Complex.re_ofReal_mul]
  have h2 : ∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t x) =
      (∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t y)) +
        ∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t (x - y)) := by
    rw [← integral_add (integrable_kernel_drift hA hB a x y) (integrable_kernel_drift hA hB a x _)]
    congr 1
    funext t
    rw [drift_sub, inner_sub_right]
    ring
  rw [integral_kernel_drift_eq_zero hA hB ha x (x - y) hblind, add_zero] at h2
  calc (1 - (v / a) ^ 2) * ((∫ t, (Real.sin t / t) ^ 2) / 2)
      ≤ ∫ t, kernel t * (inner ℂ x (drift hA hB a t x)).re := hs
    _ = (∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t y)).re := by rw [h1, h2]
    _ ≤ ‖∫ t, (kernel t : ℂ) * inner ℂ x (drift hA hB a t y)‖ := Complex.re_le_norm _
    _ ≤ (∫ t, |kernel t|) * (‖x‖ * ‖y‖) := norm_integral_kernel_drift_le hA hB a x y
    _ = (∫ t, |kernel t|) * ‖y‖ := by rw [hx, one_mul]

end Integrals

/-! ### Projections, through their coefficients -/

section Projections

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (b : OrthonormalBasis ι ℂ E) {T : E →ₗ[ℂ] E} {χ : ι → ℂ} (hχ : ∀ j, χ j = 0 ∨ χ j = 1)
  (hT : ∀ j z, inner ℂ (b j) (T z) = χ j * inner ℂ (b j) z)
include hχ hT

theorem proj_pythagoras (z : E) : ‖z‖ ^ 2 = ‖T z‖ ^ 2 + ‖z - T z‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right z, ← b.sum_sq_norm_inner_right (T z),
    ← b.sum_sq_norm_inner_right (z - T z), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sub_right, hT]
  rcases hχ j with h | h <;> simp [h]

theorem proj_orthogonal (z w : E) : inner ℂ (z - T z) (T w) = 0 := by
  rw [← b.sum_inner_mul_inner]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← inner_conj_symm (z - T z), inner_sub_right, hT, hT]
  rcases hχ j with h | h <;> simp [h]

theorem proj_idem (z : E) : T (T z) = T z :=
  ext_basis b fun j => by
    rw [hT, hT]
    rcases hχ j with h | h <;> simp [h]

end Projections

open scoped Classical in
theorem indicator_cases (p : Prop) :
    (if p then (1 : ℂ) else 0) = 0 ∨ (if p then (1 : ℂ) else 0) = 1 := by
  by_cases h : p <;> simp [h]

/-! ### The theorem -/

open scoped Classical in
/-- The theorem, for any Hermitian `B` whose eigenvalues are within `v < d/2` of those of `A` and
with `‖B - A‖ ≤ v`. -/
theorem half_gap_aux (A B : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (σ τ : Set ℝ) (hspec : Set.range hA.eigenvalues = σ ∪ τ) (d : ℝ)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) (v : ℝ) (hv0 : 0 ≤ v) (hvd : v < d / 2)
    (hV : ∀ z, ‖toEuclideanLin B z - toEuclideanLin A z‖ ≤ v * ‖z‖)
    (hmove : ∀ k, ∃ j, |hB.eigenvalues k - hA.eigenvalues j| ≤ v) :
    ‖spectralProjection A hA σ - spectralProjection B hB (openNeighborhood σ (d / 2))‖ < 1 := by
  set O := openNeighborhood σ (d / 2) with hO
  set a := d - v with ha_def
  have ha : 0 < a := by linarith
  have hva : v ≤ a := by linarith
  have hmemσ : ∀ j, hA.eigenvalues j ∈ σ ∨ hA.eigenvalues j ∈ τ := fun j => by
    rw [← Set.mem_union, ← hspec]; exact Set.mem_range_self j
  -- the two separation facts (paper, Lemma 2.1)
  have sep1 : ∀ j k, hA.eigenvalues j ∈ σ → hB.eigenvalues k ∉ O →
      a ≤ |hB.eigenvalues k - hA.eigenvalues j| := by
    intro j k hj hk
    obtain ⟨j', hj'⟩ := hmove k
    rcases hmemσ j' with h | h
    · exact absurd ⟨_, h, by linarith⟩ hk
    · have h1 := hsep _ hj _ h
      have h2 := abs_sub_le (hA.eigenvalues j) (hB.eigenvalues k) (hA.eigenvalues j')
      rw [abs_sub_comm (hA.eigenvalues j) (hB.eigenvalues k)] at h2
      linarith
  have sep2 : ∀ j k, hA.eigenvalues j ∉ σ → hB.eigenvalues k ∈ O →
      a ≤ |hB.eigenvalues k - hA.eigenvalues j| := by
    intro j k hj hk
    obtain ⟨s, hs, hks⟩ := hk
    have hjτ : hA.eigenvalues j ∈ τ := (hmemσ j).resolve_left hj
    obtain ⟨j', hj'⟩ := hmove k
    rcases hmemσ j' with h | h
    · have h1 := hsep _ h _ hjτ
      have h2 := abs_sub_le (hA.eigenvalues j') (hB.eigenvalues k) (hA.eigenvalues j)
      rw [abs_sub_comm (hA.eigenvalues j') (hB.eigenvalues k)] at h2
      linarith
    · have h1 := hsep _ hs _ h
      have h2 := abs_sub_le s (hB.eigenvalues k) (hA.eigenvalues j')
      rw [abs_sub_comm s (hB.eigenvalues k)] at h2
      linarith
  -- the constant
  set κ := (∫ t, (Real.sin t / t) ^ 2) / 2 with hκ_def
  set L := ∫ t, |kernel t| with hL_def
  set γ := (1 - (v / a) ^ 2) * κ / (L + 1) with hγ_def
  have hL : 0 ≤ L := integral_nonneg fun t => abs_nonneg _
  have hκ : 0 < κ := by have := sinc_sq_integral_pos; positivity
  have hc : 0 < 1 - (v / a) ^ 2 := by
    have h1 : v / a < 1 := (div_lt_one ha).mpr (by linarith)
    have h0 : 0 ≤ v / a := div_nonneg hv0 ha.le
    nlinarith
  have hγ : 0 < γ := by positivity
  have hγL : ∀ y : EuclideanSpace ℂ (Fin n), (1 - (v / a) ^ 2) * κ ≤ L * ‖y‖ → γ ≤ ‖y‖ := by
    intro y h
    rw [hγ_def, div_le_iff₀ (by linarith)]
    nlinarith [norm_nonneg y]
  -- the projections as maps
  set p := toEuclideanLin (spectralProjection A hA σ) with hp_def
  set q := toEuclideanLin (spectralProjection B hB O) with hq_def
  have hp : ∀ j z, inner ℂ (hA.eigenvectorBasis j) (p z) =
      (if hA.eigenvalues j ∈ σ then (1 : ℂ) else 0) * inner ℂ (hA.eigenvectorBasis j) z :=
    inner_spectralProjection A hA σ
  have hq : ∀ k z, inner ℂ (hB.eigenvectorBasis k) (q z) =
      (if hB.eigenvalues k ∈ O then (1 : ℂ) else 0) * inner ℂ (hB.eigenvectorBasis k) z :=
    inner_spectralProjection B hB O
  have hpχ := fun j => indicator_cases (hA.eigenvalues j ∈ σ)
  have hqχ := fun k => indicator_cases (hB.eigenvalues k ∈ O)
  -- normalizing
  have hscale : ∀ u : EuclideanSpace ℂ (Fin n), u ≠ 0 →
      ‖((‖u‖⁻¹ : ℝ) : ℂ) • u‖ = 1 ∧
        ∀ w : EuclideanSpace ℂ (Fin n), ‖((‖u‖⁻¹ : ℝ) : ℂ) • w‖ = ‖u‖⁻¹ * ‖w‖ := by
    intro u hu
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hw : ∀ w : EuclideanSpace ℂ (Fin n), ‖((‖u‖⁻¹ : ℝ) : ℂ) • w‖ = ‖u‖⁻¹ * ‖w‖ := by
      intro w
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm]
    refine ⟨?_, hw⟩
    rw [hw, inv_mul_cancel₀ hn.ne']
  -- `ran P` sees `Q`
  have boundP : ∀ u, p u = u → γ * ‖u‖ ≤ ‖q u‖ := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    obtain ⟨hx1, hxw⟩ := hscale u hu0
    set x := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hx_def
    have hpx : p x = x := by rw [hx_def, map_smul, hu]
    have hblind : ∀ j k, inner ℂ x (hA.eigenvectorBasis j) *
        inner ℂ (hB.eigenvectorBasis k) (x - q x) ≠ 0 →
          a ≤ |hB.eigenvalues k - hA.eigenvalues j| := by
      intro j k hne
      refine sep1 j k ?_ ?_
      · by_contra hj
        apply hne
        have h0 : inner ℂ (hA.eigenvectorBasis j) x = 0 := by
          rw [← hpx, hp]
          simp only [hj, ↓reduceIte, zero_mul]
        rw [← inner_conj_symm, h0, map_zero, zero_mul]
      · intro hk
        apply hne
        rw [inner_sub_right, hq]
        simp only [hk, ↓reduceIte, one_mul, sub_self, mul_zero]
    have h := hγL _ (visible_bound hA hB ha hv0 hva hV hx1 hblind)
    rw [hx_def, map_smul, hxw] at h
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [le_inv_mul_iff₀ hn] at h
    linarith
  -- `ran (I - P)` sees `I - Q`
  have boundI : ∀ u, p u = 0 → γ * ‖u‖ ≤ ‖u - q u‖ := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · simp
    obtain ⟨hx1, hxw⟩ := hscale u hu0
    set x := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hx_def
    have hpx : p x = 0 := by rw [hx_def, map_smul, hu, smul_zero]
    have hblind : ∀ j k, inner ℂ x (hA.eigenvectorBasis j) *
        inner ℂ (hB.eigenvectorBasis k) (x - (x - q x)) ≠ 0 →
          a ≤ |hB.eigenvalues k - hA.eigenvalues j| := by
      intro j k hne
      rw [sub_sub_cancel] at hne
      refine sep2 j k ?_ ?_
      · intro hj
        apply hne
        have h0 : inner ℂ (hA.eigenvectorBasis j) x = 0 := by
          have := hp j x
          rw [hpx, inner_zero_right] at this
          simp only [hj, ↓reduceIte, one_mul] at this
          exact this.symm
        rw [← inner_conj_symm, h0, map_zero, zero_mul]
      · by_contra hk
        apply hne
        rw [hq]
        simp only [hk, ↓reduceIte, zero_mul, mul_zero]
    have h := hγL _ (visible_bound hA hB ha hv0 hva hV hx1 hblind)
    rw [hx_def, map_smul, ← smul_sub, hxw] at h
    have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    rw [le_inv_mul_iff₀ hn] at h
    linarith
  -- assembly
  have hbound : ∀ z, ‖toEuclideanLin (spectralProjection A hA σ - spectralProjection B hB O) z‖ ≤
      Real.sqrt (1 - γ ^ 2) * ‖z‖ := by
    intro z
    have hdiff : toEuclideanLin (spectralProjection A hA σ - spectralProjection B hB O) z =
        (p z - q (p z)) - q (z - p z) := by
      rw [map_sub, LinearMap.sub_apply, map_sub]
      abel
    have hsq : ‖(p z - q (p z)) - q (z - p z)‖ ^ 2 ≤ (1 - γ ^ 2) * ‖z‖ ^ 2 := by
      have horth := proj_orthogonal hB.eigenvectorBasis hqχ hq (p z) (z - p z)
      rw [norm_sub_sq (𝕜 := ℂ), horth, map_zero, mul_zero, sub_zero]
      have hq1 := proj_pythagoras hB.eigenvectorBasis hqχ hq (p z)
      have hq2 := proj_pythagoras hB.eigenvectorBasis hqχ hq (z - p z)
      have hp1 := proj_pythagoras hA.eigenvectorBasis hpχ hp z
      have hidem := proj_idem hA.eigenvectorBasis hpχ hp z
      have b1 := boundP (p z) hidem
      have b2 := boundI (z - p z) (by rw [map_sub, hidem, sub_self])
      have b1' := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) b1 2
      have b2' := pow_le_pow_left₀ (mul_nonneg hγ.le (norm_nonneg _)) b2 2
      rw [mul_pow] at b1' b2'
      rw [hp1]
      nlinarith
    rw [hdiff]
    calc ‖(p z - q (p z)) - q (z - p z)‖ = Real.sqrt (‖(p z - q (p z)) - q (z - p z)‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((1 - γ ^ 2) * ‖z‖ ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (1 - γ ^ 2) * ‖z‖ := by
          rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hle : ‖spectralProjection A hA σ - spectralProjection B hB O‖ ≤ Real.sqrt (1 - γ ^ 2) := by
    rw [cstar_norm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) hbound
  have hlt : Real.sqrt (1 - γ ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  linarith

/-- **The half-gap theorem for Hermitian matrices.** The proof does not use that `σ` and `τ` are
nonempty (if `σ = ∅` then `P = Q = 0`), nor `0 < d`, which follows from `‖V‖ < d / 2`. -/
theorem half_gap_threshold (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (σ τ : Set ℝ) (_hσ : σ.Nonempty) (_hτ : τ.Nonempty)
    (hspec : Set.range hA.eigenvalues = σ ∪ τ) (d : ℝ) (_hd : 0 < d)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) (hV_lt : ‖V‖ < d / 2) :
    ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ < 1 := by
  refine half_gap_aux A (A + V) hA (hA.add hV) σ τ hspec d hsep ‖V‖ (norm_nonneg _) hV_lt
    (fun z => ?_) (small_moves A V hA hV)
  have h : toEuclideanLin (A + V) z - toEuclideanLin A z = toEuclideanLin V z := by
    rw [map_add, LinearMap.add_apply]
    abel
  rw [h]
  calc ‖toEuclideanLin V z‖ = ‖(EuclideanSpace.equiv (Fin n) ℂ).symm (V *ᵥ z)‖ := rfl
    _ ≤ ‖V‖ * ‖z‖ := l2_opNorm_mulVec V z

end Proof
