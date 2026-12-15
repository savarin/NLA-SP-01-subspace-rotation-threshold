/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa
-/
module

public import Solution
public import Spectral

/-! # Axiom audit for the operator foundations; including the full half-gap theorem and sharpness -/

#print axioms spectral_theorem_intrinsic
#print axioms stone_theorem_intrinsic
#print axioms NLA.SP01.half_gap_threshold
#print axioms NLA.SP01.half_gap_threshold_sharp
#print axioms NLA.SP01.operator_spectral_representations
#print axioms NLA.SP01.OperatorPVM.proj_eq_of_represents
#print axioms Proof.Operator.half_gap_of_spectral_components
#print axioms Proof.Operator.resolvent_right_identity_of_left
#print axioms Proof.Operator.not_mem_spectrum_of_left_resolvent
#print axioms Proof.Operator.not_mem_spectrum_boundedPerturbation_of_resolvent
#print axioms Proof.Operator.ae_mem_operatorSpectrum
#print axioms PVM.integral_const_mul
#print axioms PVM.integral_apply_congr_ae
#print axioms PVM.represents_iff_unboundedIntegral_eq
#print axioms Proof.Operator.exists_resolvent_of_spectrum_separation
#print axioms Proof.Operator.perturbed_spectrum_approximation

#print axioms NLA.SP01.operator_half_gap_threshold
#print axioms NLA.SP01.operator_half_gap_threshold_sharp
#print axioms Proof.Operator.operatorSpectrum_fullOperator
#print axioms Proof.Operator.matrixOperator_proj_eq
#print axioms PVM.Represents.proj_apply_of_eigenvalue
