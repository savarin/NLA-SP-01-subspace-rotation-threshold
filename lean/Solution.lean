/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/

module

public import Proof

/-!
# The half-gap threshold for spectral-subspace rotation (Solution)

Repeats the definitions and selected statements from `Challenge.lean`, and proves all four
theorems from the proof library under `lean/Proof/`.
-/

@[expose] public section

namespace NLA.SP01

open Matrix
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

open scoped Classical in
/-- The spectral projection `E_A(S)` of a Hermitian matrix `A` onto its eigenvalues in `S`:
`U diag(1_S(λ_i)) U*`, where `A = U diag(λ_i) U*` is Mathlib's spectral decomposition. -/
noncomputable def spectralProjection (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (S : Set ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i => if hA.eigenvalues i ∈ S then (1 : ℂ) else 0) *
    star (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

/-- `O_r(S)`: the real numbers closer than `r` to some point of `S`. -/
def openNeighborhood (S : Set ℝ) (r : ℝ) : Set ℝ :=
  {x | ∃ s ∈ S, |x - s| < r}

/-- **SP-01 for Hermitian matrices.** If the eigenvalues of `A` split into nonempty sets `σ`
and `τ` at distance at least `d > 0`, and the Hermitian perturbation `V` has norm below half of
`d`, then the spectral projections `P = E_A(σ)` and `Q = E_{A+V}(O_{d/2}(σ))` satisfy
`‖P - Q‖ < 1`. -/
theorem half_gap_threshold (A V : Matrix (Fin n) (Fin n) ℂ) (hA : A.IsHermitian)
    (hV : V.IsHermitian) (σ τ : Set ℝ) (hσ : σ.Nonempty) (hτ : τ.Nonempty)
    (hspec : Set.range hA.eigenvalues = σ ∪ τ) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) (hV_lt : ‖V‖ < d / 2) :
    ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ < 1 :=
  Proof.half_gap_threshold A V hA hV σ τ hσ hτ hspec d hd hsep hV_lt

/-- **The threshold is sharp.** For every `d > 0` there are 2 × 2 Hermitian matrices meeting every
hypothesis of `half_gap_threshold` except that `‖V‖ = d / 2`, for which `‖P - Q‖ = 1`. -/
theorem half_gap_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (A V : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) (hV : V.IsHermitian) (σ τ : Set ℝ),
      σ.Nonempty ∧ τ.Nonempty ∧ Set.range hA.eigenvalues = σ ∪ τ ∧
      (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) ∧ ‖V‖ = d / 2 ∧
      ‖spectralProjection A hA σ -
        spectralProjection (A + V) (hA.add hV) (openNeighborhood σ (d / 2))‖ = 1 := by
  exact Proof.half_gap_threshold_sharp d hd

section Operators

open Function MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Add a bounded operator on exactly the original domain. -/
def boundedPerturbation (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E) : E →ₗ.[ℂ] E where
  domain := A.domain
  toFun := A.toFun + V.toLinearMap.comp A.domain.subtype

/-- The real spectrum: failure of an everywhere-defined bounded two-sided resolvent.
The range condition makes both identities meaningful even when `A` is unbounded. -/
def operatorSpectrum (A : E →ₗ.[ℂ] E) : Set ℝ :=
  {r | ¬ ∃ (R : E →L[ℂ] E) (hR : ∀ y, R y ∈ A.domain),
    (∀ y, A ⟨R y, hR y⟩ - (r : ℂ) • R y = y) ∧
    ∀ x : A.domain, R (A x - (r : ℂ) • (x : E)) = (x : E)}

/-- A projection-valued measure on `ℝ`, countably additive in the strong
operator topology. Its laws are imposed on Borel-measurable sets. -/
structure OperatorPVM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] where
  proj : Set ℝ → (E →L[ℂ] E)
  isOrthogonalProjection : ∀ S, MeasurableSet S →
    IsSelfAdjoint (proj S) ∧ IsIdempotentElem (proj S)
  empty : proj ∅ = 0
  univ : proj Set.univ = 1
  inter : ∀ S T, MeasurableSet S → MeasurableSet T →
    proj (S ∩ T) = proj S * proj T
  countably_additive : ∀ (S : ℕ → Set ℝ),
    (∀ i, MeasurableSet (S i)) →
    Pairwise (Disjoint on S) →
    ∀ x, Filter.Tendsto (fun n => ∑ i ∈ Finset.range n, proj (S i) x)
      Filter.atTop (nhds (proj (⋃ i, S i) x))

/-- `E_pvm` represents `A` when its scalar measures are the diagonal matrix
coefficients of the spectral projections, `A` has precisely their finite
second-moment domain, and the diagonal matrix coefficient of `A` is their
first moment. Complex polarization recovers all mixed matrix coefficients. -/
def OperatorPVM.Represents (E_pvm : OperatorPVM E) (A : E →ₗ.[ℂ] E) : Prop :=
  ∃ scalarMeasure : E → Measure ℝ,
    (∀ (x : E) (S : Set ℝ), MeasurableSet S →
      scalarMeasure x S =
        ENNReal.ofReal ((@inner ℂ E _ (E_pvm.proj S x) x).re)) ∧
    (∀ x : E, x ∈ A.domain ↔
      ∫⁻ t, ‖(t : ℂ)‖₊ ^ 2 ∂(scalarMeasure x) < ⊤) ∧
    (∀ x : A.domain,
      @inner ℂ E _ (x : E) (A x) =
        ∫ t, (t : ℂ) ∂(scalarMeasure (x : E)))

/-- The full operator target: both measures exist, and every representing pair satisfies
the bound. Existence in the conclusion prevents vacuity. Borel uniqueness makes the
projection inequality independent of any choices of representation. -/
def operatorHalfGapStatement : Prop :=
  ∀ (A : E →ₗ.[ℂ] E) (V : E →L[ℂ] E), IsSelfAdjoint A → IsSelfAdjoint V →
    ∀ (σ τ : Set ℝ), σ.Nonempty → τ.Nonempty → IsClosed σ → IsClosed τ →
      operatorSpectrum A = σ ∪ τ → ∀ d : ℝ, 0 < d →
        (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) → ‖V‖ < d / 2 →
          (∃ EA EB : OperatorPVM E, EA.Represents A ∧
            EB.Represents (boundedPerturbation A V)) ∧
          (∀ EA EB : OperatorPVM E, EA.Represents A →
            EB.Represents (boundedPerturbation A V) →
            ‖EA.proj σ - EB.proj (openNeighborhood σ (d / 2))‖ < 1)

/-- Transport a library spectral measure to the complete, inline boundary definition. -/
def OperatorPVM.ofRoot (P : _root_.PVM E) : OperatorPVM E where
  proj := P.proj
  isOrthogonalProjection := P.isOrthogonalProjection
  empty := P.empty
  univ := P.univ
  inter := P.inter
  countably_additive := P.countably_additive

/-- Transport an inline boundary measure to the reusable library. -/
def OperatorPVM.toRoot (P : OperatorPVM E) : _root_.PVM E where
  proj := P.proj
  isOrthogonalProjection := P.isOrthogonalProjection
  empty := P.empty
  univ := P.univ
  inter := P.inter
  countably_additive := P.countably_additive

/-- The operator target's two representing measures exist for every self-adjoint `A` and `V`.
No gap, smallness or pre-existing spectral-measure premise is needed. -/
theorem operator_spectral_representations (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) :
    ∃ EA EB : OperatorPVM E, EA.Represents A ∧ EB.Represents (boundedPerturbation A V) := by
  obtain ⟨EA, EB, hEA, hEB⟩ :=
    Proof.Operator.boundedPerturbation_spectral_representations A hA V hV
  refine ⟨OperatorPVM.ofRoot EA, OperatorPVM.ofRoot EB, ?_, ?_⟩
  · exact hEA
  · exact hEB

/-- Boundary representations of the same self-adjoint operator have identical Borel projections. -/
theorem OperatorPVM.proj_eq_of_represents (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (P Q : OperatorPVM E) (hP : P.Represents A) (hQ : Q.Represents A)
    (S : Set ℝ) (hS : MeasurableSet S) : P.proj S = Q.proj S := by
  have hP' : (OperatorPVM.toRoot P).Represents A := hP
  have hQ' : (OperatorPVM.toRoot Q).Represents A := hQ
  exact hP'.proj_eq_on_measurable hA hQ' S hS

/-- **SP-01 for possibly unbounded self-adjoint operators.** Both spectral measures exist,
and every pair representing `A` and `A+V` satisfies the strict half-gap projection bound. -/
theorem operator_half_gap_threshold : operatorHalfGapStatement (E := E) := by
  intro A V hA hV S T hSne hTne hS hT hspec d hd hsep hsmall
  refine ⟨operator_spectral_representations A hA V hV, ?_⟩
  intro EA EB hEA hEB
  exact Proof.Operator.half_gap_threshold A hA V hV S T hSne hTne hS hT hspec d hd
    hsep hsmall (OperatorPVM.toRoot EA) (OperatorPVM.toRoot EB) hEA hEB

/-- **Operator sharpness.** At norm `d/2`, the two-dimensional matrix example is an
operator example with projection distance one for every representing pair of spectral measures. -/
theorem operator_half_gap_threshold_sharp (d : ℝ) (hd : 0 < d) :
    ∃ (A : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2))
      (V : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (σ τ : Set ℝ),
      IsSelfAdjoint A ∧ IsSelfAdjoint V ∧ σ.Nonempty ∧ τ.Nonempty ∧ IsClosed σ ∧ IsClosed τ ∧
      operatorSpectrum A = σ ∪ τ ∧ (∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) ∧ ‖V‖ = d / 2 ∧
      (∃ EA EB : OperatorPVM (EuclideanSpace ℂ (Fin 2)),
        EA.Represents A ∧ EB.Represents (boundedPerturbation A V)) ∧
      (∀ EA EB : OperatorPVM (EuclideanSpace ℂ (Fin 2)), EA.Represents A →
        EB.Represents (boundedPerturbation A V) →
        ‖EA.proj σ - EB.proj (openNeighborhood σ (d / 2))‖ = 1) := by
  obtain ⟨A, V, S, T, hA, hV, hSne, hTne, hS, hT, hspec, hsep, hnorm, hex, hbound⟩ :=
    Proof.Operator.half_gap_threshold_sharp d hd
  refine ⟨A, V, S, T, hA, hV, hSne, hTne, hS, hT, hspec, hsep, hnorm, ?_, ?_⟩
  · obtain ⟨P, Q, hP, hQ⟩ := hex
    exact ⟨OperatorPVM.ofRoot P, OperatorPVM.ofRoot Q, hP, hQ⟩
  · intro EA EB hEA hEB
    exact hbound (OperatorPVM.toRoot EA) (OperatorPVM.toRoot EB) hEA hEB

end Operators

end NLA.SP01
