/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof.Defs
import Mathlib.Tactic.Ring

/-!
# Sharpness of the half-gap threshold (Example 1.3)

Both diagonal entries land at the midpoint. The open window excludes that point, so
the new spectral projection is zero. The old one has a unit diagonal coefficient
in its eigenbasis. Only the range of the eigenvalues matters, irrespective of their order.
-/

@[expose] public section

namespace Proof

open Matrix
open scoped Matrix.Norms.L2Operator Classical

private theorem hermitian_real_diagonal (f : Fin 2 → ℝ) :
    (diagonal (fun i => (f i : ℂ))).IsHermitian := by
  apply isHermitian_diagonal_iff.mpr
  intro i
  rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]

private theorem real_spectrum_diagonal (f : Fin 2 → ℝ) :
    spectrum ℝ (diagonal (fun i => (f i : ℂ))) = Set.range f := by
  ext s
  rw [← spectrum.algebraMap_mem_iff ℂ, spectrum_diagonal]
  change (∃ i, (f i : ℂ) = (s : ℂ)) ↔ ∃ i, f i = s
  simp only [Complex.ofReal_inj]

/-- In the eigenbasis the coefficients have norm at most one, and one attains it. -/
private theorem spectralProjection_norm_of_mem {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) (S : Set ℝ)
    (j : Fin n) (hj : hM.eigenvalues j ∈ S) : ‖spectralProjection M hM S‖ = 1 := by
  simp only [spectralProjection, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    by_cases hi : hM.eigenvalues i ∈ S <;> simp [hi]
  · refine le_trans ?_ (norm_le_pi_norm _ j)
    simp [hj]

/-- **The threshold is sharp.** For every `d > 0` there are 2 × 2 Hermitian matrices meeting every
hypothesis of `half_gap_threshold` except that `‖V‖ = d / 2`, for which `‖P - Q‖ = 1`. -/
theorem half_gap_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (A V : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian) (σ τ : Set ℝ),
      σ.Nonempty ∧ τ.Nonempty ∧ Set.range hA.eigenvalues = σ ∪ τ ∧
      (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) ∧ ‖V‖ = d / 2 ∧
      ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ = 1 := by
  let f : Fin 2 → ℝ := fun i => if i = 0 then 0 else d
  let g : Fin 2 → ℝ := fun i => d / 2 - f i
  let A := diagonal (fun i => (f i : ℂ))
  let V := diagonal (fun i => (g i : ℂ))
  have hA : A.IsHermitian := hermitian_real_diagonal f
  have hV : V.IsHermitian := hermitian_real_diagonal g
  have hd2 : 0 < d / 2 := half_pos hd
  have hspec : Set.range hA.eigenvalues = ({0} : Set ℝ) ∪ {d} := by
    rw [← hA.spectrum_real_eq_range_eigenvalues]
    change spectrum ℝ (diagonal (fun i => (f i : ℂ))) = _
    rw [real_spectrum_diagonal]
    ext s
    simp [Set.mem_range, Fin.exists_fin_two, f, eq_comm]
    exact or_comm
  refine ⟨A, V, hA, hV, {0}, {d}, ⟨0, rfl⟩, ⟨d, rfl⟩, hspec, ?_, ?_, ?_⟩
  · intro s hs t ht
    simp only [Set.mem_singleton_iff.mp hs, Set.mem_singleton_iff.mp ht, zero_sub, abs_neg,
      abs_of_pos hd, le_refl]
  · -- The two entries of V are d/2 and −d/2.
    have hn (i : Fin 2) : ‖(g i : ℂ)‖ = d / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hi : i = 0
      · simp [g, f, hi, abs_of_pos hd2]
      · simp only [g, f, hi, ↓reduceIte]
        rw [show d / 2 - d = -(d / 2) by ring, abs_neg, abs_of_pos hd2]
    change ‖diagonal (fun i => (g i : ℂ))‖ = _
    rw [l2_opNorm_diagonal]
    exact le_antisymm ((pi_norm_le_iff_of_nonneg hd2.le).mpr fun i => (hn i).le)
      ((hn 0).symm.le.trans (norm_le_pi_norm (fun i => (g i : ℂ)) 0))
  · -- The whole perturbed spectrum lies at the excluded endpoint.
    have hsum (i : Fin 2) : f i + g i = d / 2 := by
      rw [add_comm]
      exact sub_add_cancel _ _
    have hB : A + V = diagonal (fun _ : Fin 2 => ((d / 2 : ℝ) : ℂ)) := by
      simp only [A, V, diagonal_add, ← Complex.ofReal_add, hsum]
    have hspecB : spectrum ℝ (A + V) = Set.range (fun _ : Fin 2 => d / 2) := by
      rw [hB]
      exact real_spectrum_diagonal (fun _ => d / 2)
    have hmiss (i : Fin 2) :
        (hA.add hV).eigenvalues i ∉ openNeighborhood {0} (d / 2) := by
      have hi := (hA.add hV).eigenvalues_mem_spectrum_real i
      rw [hspecB] at hi
      obtain ⟨_, he⟩ := hi
      rintro ⟨s, hs, hlt⟩
      rw [← he, Set.mem_singleton_iff.mp hs, sub_zero, abs_of_pos hd2] at hlt
      exact (lt_irrefl _) hlt
    have hQ : spectralProjection (A + V) (hA.add hV) (openNeighborhood {0} (d / 2)) = 0 := by
      simp only [spectralProjection, hmiss, ↓reduceIte, diagonal_zero, mul_zero, zero_mul]
    rw [hQ, sub_zero]
    have hz : 0 ∈ Set.range hA.eigenvalues := by
      rw [hspec]
      exact Or.inl rfl
    obtain ⟨j, hj⟩ := hz
    exact spectralProjection_norm_of_mem A hA {0} j (Set.mem_singleton_iff.mpr hj)

end Proof
