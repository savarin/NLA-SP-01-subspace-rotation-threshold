/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Proof.OperatorBounded
public import Proof.Main
public import Proof.Sharpness
public import Spectral.PVM.Eigenvector

/-! # The Hermitian-matrix instance of the partial-operator spectral theorem -/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Proof.Operator

variable {n : ℕ}

noncomputable def matrixOperator (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →ₗ.[ℂ] EuclideanSpace ℂ (Fin n) :=
  fullOperator ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M)

theorem matrixOperator_isSelfAdjoint (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian) :
    IsSelfAdjoint (matrixOperator M) :=
  fullOperator_isSelfAdjoint _ (hM.isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)))

theorem operatorSpectrum_matrixOperator (M : Matrix (Fin n) (Fin n) ℂ) :
    operatorSpectrum (matrixOperator M) = spectrum ℝ M := by
  rw [matrixOperator, operatorSpectrum_fullOperator]
  ext r
  calc
    r ∈ spectrum ℝ ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M) ↔
        (r : ℂ) ∈ spectrum ℂ ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) M) :=
      (spectrum.algebraMap_mem_iff ℂ).symm
    _ ↔ (r : ℂ) ∈ spectrum ℂ M := by
      rw [AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))]
    _ ↔ r ∈ spectrum ℝ M := spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := M) (r := r)

theorem matrixOperator_add (M V : Matrix (Fin n) (Fin n) ℂ) :
    boundedPerturbation (matrixOperator M)
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) V) = matrixOperator (M + V) := by
  rw [matrixOperator, matrixOperator, map_add, fullOperator_add]

theorem matrixOperator_proj_eq (M : Matrix (Fin n) (Fin n) ℂ) (hM : M.IsHermitian)
    (P : PVM (EuclideanSpace ℂ (Fin n))) (hP : P.Represents (matrixOperator M))
    (S : Set ℝ) (hS : MeasurableSet S) :
    P.proj S = (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)) (Proof.spectralProjection M hM S) := by
  classical
  have heq : (P.proj S).toLinearMap =
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))
        (Proof.spectralProjection M hM S)).toLinearMap := by
    apply hM.eigenvectorBasis.toBasis.ext
    intro j
    have heigen : matrixOperator M ⟨hM.eigenvectorBasis j, Submodule.mem_top⟩ =
        (hM.eigenvalues j : ℂ) • hM.eigenvectorBasis j := by
      change Matrix.toEuclideanLin M (hM.eigenvectorBasis j) = _
      exact toEuclideanLin_eigenvectorBasis hM j
    have hleft := PVM.Represents.proj_apply_of_eigenvalue P (matrixOperator M)
      (matrixOperator_isSelfAdjoint M hM) hP
      ⟨hM.eigenvectorBasis j, Submodule.mem_top⟩ (hM.eigenvalues j) heigen S hS
    exact hleft.trans (Proof.spectralProjection_eigenvector M hM S j).symm
  apply ContinuousLinearMap.ext
  intro x
  exact congrArg (fun T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) => T x) heq

/-- The existing matrix sharpness example is an operator example, for every representing pair. -/
theorem half_gap_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (S T : Set ℝ),
      IsSelfAdjoint A ∧ IsSelfAdjoint V ∧ S.Nonempty ∧ T.Nonempty ∧ IsClosed S ∧ IsClosed T ∧
      operatorSpectrum A = S ∪ T ∧ (∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|) ∧ ‖V‖ = d / 2 ∧
      (∃ P Q : PVM (EuclideanSpace ℂ (Fin 2)),
        P.Represents A ∧ Q.Represents (boundedPerturbation A V)) ∧
      (∀ P Q : PVM (EuclideanSpace ℂ (Fin 2)), P.Represents A →
        Q.Represents (boundedPerturbation A V) →
        ‖P.proj S - Q.proj (Proof.openNeighborhood S (d / 2))‖ = 1) := by
  obtain ⟨M, W, hM, hW, S, T, hSne, hTne, hspec, hsep, hnorm, hangle⟩ :=
    Proof.half_gap_threshold_sharp d hd
  have hSfin : S.Finite := (Set.finite_range hM.eigenvalues).subset (by
    intro r hr
    rw [hspec]
    exact Or.inl hr)
  have hTfin : T.Finite := (Set.finite_range hM.eigenvalues).subset (by
    intro r hr
    rw [hspec]
    exact Or.inr hr)
  have hA := matrixOperator_isSelfAdjoint M hM
  have hV : IsSelfAdjoint ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) W) :=
    hW.isSelfAdjoint.map (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2))
  refine ⟨matrixOperator M, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) W, S, T, hA, hV,
    hSne, hTne, hSfin.isClosed, hTfin.isClosed, ?_, hsep, ?_, ?_, ?_⟩
  · rw [operatorSpectrum_matrixOperator, hM.spectrum_real_eq_range_eigenvalues, hspec]
  · rw [Matrix.l2_opNorm_toEuclideanCLM, hnorm]
  · exact boundedPerturbation_spectral_representations (matrixOperator M) hA
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)) W) hV
  · intro P Q hP hQ
    have hQ' : Q.Represents (matrixOperator (M + W)) := by
      rwa [matrixOperator_add] at hQ
    rw [matrixOperator_proj_eq M hM P hP S hSfin.isClosed.measurableSet,
      matrixOperator_proj_eq (M + W) (hM.add hW) Q hQ'
        (Proof.openNeighborhood S (d / 2)) (measurableSet_openNeighborhood S hSne _),
      ← map_sub (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin 2)), Matrix.l2_opNorm_toEuclideanCLM]
    exact hangle

end Proof.Operator
