# Operator proof map

The full threshold and sharpness have Lean proofs; current kernel/Comparator evidence is in `verification-2.md`.
Claude reviewed boundary fidelity (user relay, block 2). All operator conclusions now assert existence
and the bound for every representing pair. Linux Palomar checks and catalog promotion remain pending.
Names below have prefix `Proof.Operator.` unless another namespace is shown.

| Claim and assumptions | Declaration / file |
| --- | --- |
| Self-adjoint partial `A`, bounded self-adjoint `V`: same domain, self-adjoint `A+V` | `boundedPerturbation_isSelfAdjoint`; `OperatorPerturbation` |
| Both representing PVMs exist without a gap/smallness premise | `NLA.SP01.operator_spectral_representations`; `Solution` |
| Representations of the same self-adjoint operator agree on Borel projections | `NLA.SP01.OperatorPVM.proj_eq_of_represents`; `Solution` |
| Same generator domain, bounded difference: Duhamel and derivative on every vector | `StrongContUnitary.relative_sub_eq_integral`, `relative_hasDerivAt`; `Spectral/Stone/Relative` |
| Self-adjoint `A,V`, `a>0`, unit vector: velocity at most `‖V‖/a` | `hasDerivAt_drift`, `norm_driftVelocity_le`; `OperatorVelocity` |
| Additionally `‖V‖≤a`: scalar positive score | `score_drift`; `OperatorVelocity` |
| Two PVMs, nonempty Borel sets separated by `a>0`, supported vectors | `integral_kernel_inner_phaseGroups_eq_zero`; `OperatorBlindSpot` |
| Orthogonal projections with positive uniform visibility: difference norm `<1` | `norm_sub_projections_lt_one`; `OperatorGeometry` |
| Complementary components cross-separated by `a>‖V‖`: conditional assembly | `half_gap_of_spectral_components`; `OperatorMain` |
| Real shift of self-adjoint `A`: bounded right resolvent implies both inverse identities | `resolvent_right_identity_of_left`; `OperatorResolvent` |
| Bounded `V`, original resolvent `R`, `‖VR‖<1`: perturbed resolvent | `not_mem_spectrum_boundedPerturbation_of_resolvent`; `OperatorResolvent` |
| Intrinsic PVM of self-adjoint `A`: scalar support lies in its resolvent spectrum | `ae_mem_operatorSpectrum`; `OperatorSupport` |
| Distance at least `δ>0` from the spectrum: resolvent norm at most `1/δ` | `exists_resolvent_of_spectrum_separation`; `OperatorInverse` |
| Perturbed spectral point: original spectral point within each radius `δ>‖V‖` | `perturbed_spectrum_approximation`; `OperatorInverse` |
| Closed nonempty split: closed `‖V‖` neighborhoods contain the perturbed spectrum | `perturbed_spectrum_subset_neighborhoods`; `OperatorWindow` |
| Gap `d`, norm `<d/2`: neighborhood cross gaps `d-‖V‖`, and open-window equality on support | `cross_gap_closedNeighborhood`, `mem_openNeighborhood_iff_on_neighborhoods`; `OperatorWindow` |
| Scalar-a.e. equal Borel sets have identical spectral projections | `PVM.proj_eq_of_ae_eq`; `Spectral/PVM/Projections` |
| Every full set for all scalar measures has projection identity | `PVM.proj_eq_one_of_ae_mem`; `Spectral/PVM/Projections` |
| All catalog hypotheses: no additional component premises | `half_gap_threshold`; `OperatorWindow`; boundary `NLA.SP01.operator_half_gap_threshold` |
| Bounded operator as a total partial operator: same real spectrum | `operatorSpectrum_fullOperator`; `OperatorBounded` |
| Hermitian matrix as an operator: every representing PVM has the usual Borel projections | `matrixOperator_proj_eq`; `OperatorMatrix`; eigenvector support in `Spectral/PVM/Eigenvector` |
| Original matrix example gives operator sharpness for every representing pair | `half_gap_threshold_sharp`; `OperatorMatrix`; boundary `NLA.SP01.operator_half_gap_threshold_sharp` |

The blind-spot proof uses finite nearest-point phase representatives, pointwise on each spectral set,
scalar support there, norm bound one and dominated convergence. No product spectral measure is needed.
The full assembly assumes no eigenbasis, finite dimension, norm attainment, compact resolvent, rank bound,
bounded spectrum or ordering of the two spectral components. The matrix bridge is used only for sharpness.
