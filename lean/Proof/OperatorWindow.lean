/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Proof.OperatorInverse
public import Proof.OperatorMain
public import Spectral.PVM.Projections
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Closed spectral neighborhoods and the open half-gap window -/

@[expose] public section

open MeasureTheory

namespace Proof.Operator

noncomputable def closedNeighborhood (S : Set ℝ) (v : ℝ) : Set ℝ :=
  {r | Metric.infDist r S ≤ v}

theorem isClosed_closedNeighborhood (S : Set ℝ) (v : ℝ) :
    IsClosed (closedNeighborhood S v) :=
  isClosed_le (Metric.continuous_infDist_pt S) continuous_const

theorem mem_closedNeighborhood_iff (S : Set ℝ) (hS : IsClosed S) (hne : S.Nonempty)
    (r v : ℝ) : r ∈ closedNeighborhood S v ↔ ∃ s ∈ S, |r - s| ≤ v := by
  constructor
  · intro hr
    change Metric.infDist r S ≤ v at hr
    obtain ⟨s, hs, heq⟩ := hS.exists_infDist_eq_dist hne r
    exact ⟨s, hs, by simpa only [← Real.dist_eq, ← heq] using hr⟩
  · rintro ⟨s, hs, hdist⟩
    exact (Metric.infDist_le_dist_of_mem hs).trans (by simpa only [Real.dist_eq] using hdist)

theorem nonempty_closedNeighborhood (S : Set ℝ) (hne : S.Nonempty) (v : ℝ) (hv : 0 ≤ v) :
    (closedNeighborhood S v).Nonempty := by
  obtain ⟨s, hs⟩ := hne
  exact ⟨s, by change Metric.infDist s S ≤ v; rw [Metric.infDist_zero_of_mem hs]; exact hv⟩

theorem measurableSet_openNeighborhood (S : Set ℝ) (hne : S.Nonempty) (r : ℝ) :
    MeasurableSet (Proof.openNeighborhood S r) := by
  have heq : Proof.openNeighborhood S r = {x | Metric.infDist x S < r} := by
    ext x
    simp only [Proof.openNeighborhood, Set.mem_ofPred_eq, Metric.infDist_lt_iff hne, Real.dist_eq]
  rw [heq]
  exact (isOpen_lt (Metric.continuous_infDist_pt S) continuous_const).measurableSet

theorem cross_gap_closedNeighborhood (S T : Set ℝ) (hT : IsClosed T) (hTne : T.Nonempty)
    (d v : ℝ) (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|)
    (s : ℝ) (hs : s ∈ S) (r : ℝ) (hr : r ∈ closedNeighborhood T v) :
    d - v ≤ |r - s| := by
  obtain ⟨t, ht, hrt⟩ := (mem_closedNeighborhood_iff T hT hTne r v).mp hr
  have htri := abs_sub_le s r t
  rw [abs_sub_comm s r] at htri
  linarith [hsep s hs t ht]

theorem disjoint_closedNeighborhoods (S T : Set ℝ) (hS : IsClosed S) (hT : IsClosed T)
    (hSne : S.Nonempty) (hTne : T.Nonempty) (d v : ℝ) (hv : v < d / 2)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|) :
    Disjoint (closedNeighborhood S v) (closedNeighborhood T v) := by
  apply Set.disjoint_left.mpr
  intro r hrS hrT
  obtain ⟨s, hs, hrs⟩ := (mem_closedNeighborhood_iff S hS hSne r v).mp hrS
  have hgap := cross_gap_closedNeighborhood S T hT hTne d v hsep s hs r hrT
  linarith

theorem mem_openNeighborhood_iff_on_neighborhoods (S T : Set ℝ)
    (hS : IsClosed S) (hT : IsClosed T) (hSne : S.Nonempty) (hTne : T.Nonempty)
    (d v : ℝ) (hv : v < d / 2) (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|)
    (r : ℝ) (hr : r ∈ closedNeighborhood S v ∪ closedNeighborhood T v) :
    r ∈ Proof.openNeighborhood S (d / 2) ↔ r ∈ closedNeighborhood S v := by
  constructor
  · rintro ⟨s, hs, hrs⟩
    rcases hr with hr | hr
    · exact hr
    · have hgap := cross_gap_closedNeighborhood S T hT hTne d v hsep s hs r hr
      linarith
  · intro hrS
    obtain ⟨s, hs, hrs⟩ := (mem_closedNeighborhood_iff S hS hSne r v).mp hrS
    exact ⟨s, hs, hrs.trans_lt hv⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem perturbed_spectrum_subset_neighborhoods (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (S T : Set ℝ) (hspec : operatorSpectrum A = S ∪ T) :
    operatorSpectrum (boundedPerturbation A V) ⊆
      closedNeighborhood S ‖V‖ ∪ closedNeighborhood T ‖V‖ := by
  intro r hr
  by_contra hn
  have hS : ‖V‖ < Metric.infDist r S := lt_of_not_ge (fun h => hn (Or.inl h))
  have hT : ‖V‖ < Metric.infDist r T := lt_of_not_ge (fun h => hn (Or.inr h))
  let δ := min (Metric.infDist r S) (Metric.infDist r T)
  have hδ : ‖V‖ < δ := lt_min hS hT
  obtain ⟨s, hs, hdist⟩ := perturbed_spectrum_approximation A hA V r hr δ hδ
  rw [hspec] at hs
  have hd : Metric.infDist r S ≤ |s - r| ∨ Metric.infDist r T ≤ |s - r| := by
    rcases hs with hs | hs
    · exact Or.inl (by
        simpa only [Real.dist_eq, abs_sub_comm] using Metric.infDist_le_dist_of_mem (x := r) hs)
    · exact Or.inr (by
        simpa only [Real.dist_eq, abs_sub_comm] using Metric.infDist_le_dist_of_mem (x := r) hs)
  rcases hd with hd | hd
  · exact (not_lt_of_ge ((min_le_left _ _).trans hd)) hdist
  · exact (not_lt_of_ge ((min_le_right _ _).trans hd)) hdist

/-- The full strict half-gap bound for every pair of intrinsic spectral representations. -/
theorem half_gap_threshold (A : E →ₗ.[ℂ] E) (hA : IsSelfAdjoint A)
    (V : E →L[ℂ] E) (hV : IsSelfAdjoint V) (S T : Set ℝ)
    (hSne : S.Nonempty) (hTne : T.Nonempty) (hS : IsClosed S) (hT : IsClosed T)
    (hspec : operatorSpectrum A = S ∪ T) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, d ≤ |s - t|) (hsmall : ‖V‖ < d / 2)
    (P Q : PVM E) (hP : P.Represents A) (hQ : Q.Represents (boundedPerturbation A V)) :
    ‖P.proj S - Q.proj (Proof.openNeighborhood S (d / 2))‖ < 1 := by
  let U := closedNeighborhood S ‖V‖
  let W := closedNeighborhood T ‖V‖
  have hU : MeasurableSet U := (isClosed_closedNeighborhood S ‖V‖).measurableSet
  have hW : MeasurableSet W := (isClosed_closedNeighborhood T ‖V‖).measurableSet
  have hUn : U.Nonempty := nonempty_closedNeighborhood S hSne ‖V‖ (norm_nonneg _)
  have hWn : W.Nonempty := nonempty_closedNeighborhood T hTne ‖V‖ (norm_nonneg _)
  have hST : Disjoint S T := by
    apply Set.disjoint_left.mpr
    intro r hrS hrT
    have hz := hsep r hrS r hrT
    rw [sub_self, abs_zero] at hz
    linarith
  have hUW : Disjoint U W := disjoint_closedNeighborhoods S T hS hT hSne hTne d ‖V‖ hsmall hsep
  have hPsum : P.proj S + P.proj T = 1 := by
    rw [← P.proj_union hS.measurableSet hT.measurableSet hST]
    apply P.proj_eq_one_of_ae_mem (S ∪ T) (hS.measurableSet.union hT.measurableSet)
    intro x
    filter_upwards [ae_mem_operatorSpectrum A hA P hP x] with r hr
    rwa [hspec] at hr
  have hQsupport (x : E) : ∀ᵐ r ∂Q.scalarMeasure x, r ∈ U ∪ W := by
    filter_upwards [ae_mem_operatorSpectrum (boundedPerturbation A V)
      (boundedPerturbation_isSelfAdjoint A hA V hV) Q hQ x] with r hr
    exact perturbed_spectrum_subset_neighborhoods A hA V S T hspec hr
  have hQsum : Q.proj U + Q.proj W = 1 := by
    rw [← Q.proj_union hU hW hUW]
    exact Q.proj_eq_one_of_ae_mem (U ∪ W) (hU.union hW) hQsupport
  have hQwindow : Q.proj (Proof.openNeighborhood S (d / 2)) = Q.proj U := by
    apply Q.proj_eq_of_ae_eq _ _ (measurableSet_openNeighborhood S hSne _) hU
    intro x
    filter_upwards [hQsupport x] with r hr
    exact mem_openNeighborhood_iff_on_neighborhoods S T hS hT hSne hTne d ‖V‖ hsmall hsep r hr
  rw [hQwindow]
  apply half_gap_of_spectral_components A hA V hV P Q hP hQ S T U W
    hS.measurableSet hT.measurableSet hU hW hSne hTne hUn hWn hPsum hQsum
    (d - ‖V‖) (by linarith) (by linarith)
  · exact cross_gap_closedNeighborhood S T hT hTne d ‖V‖ hsep
  · apply cross_gap_closedNeighborhood T S hS hSne d ‖V‖
    intro t ht s hs
    simpa only [abs_sub_comm] using hsep s hs t ht

end Proof.Operator
