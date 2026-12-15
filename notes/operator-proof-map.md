# Operator proof map

Status: supporting Lean proofs exist; the full catalog operator theorem remains open.
Lean kernel and independent NanoDa replay are recorded in `verification.md`.
Independent statement review is pending. No new mathematical axiom or admitted proof is used.

Names below have prefix `Proof.Operator.` unless shown otherwise.

| Claim and assumptions | Checked declaration / file |
| --- | --- |
| Self-adjoint partial `A`, bounded self-adjoint `V`: same domain and self-adjoint `A+V` | `boundedPerturbation_adjoint_domain`, `boundedPerturbation_isSelfAdjoint`; `OperatorPerturbation` |
| Both intrinsic spectral measures exist, no gap/smallness premise | `NLA.SP01.operator_spectral_representations`; `Solution` |
| Boundary representations agree on Borel projections | `NLA.SP01.OperatorPVM.proj_eq_of_represents`; `Solution` |
| Same generator domain, bounded difference: strong Duhamel identity and derivative for every vector | `StrongContUnitary.relative_sub_eq_integral`, `relative_hasDerivAt`; `Spectral/Stone/Relative` |
| Self-adjoint `A,V`, `a>0`: velocity at most `‖V‖/a` on unit vectors | `hasDerivAt_drift`, `norm_driftVelocity_le`; `OperatorVelocity` |
| Additionally `‖V‖≤a`: scalar positive-score inequality | `score_drift`; `OperatorVelocity` |
| Two PVMs, Borel nonempty `S,T`, distance at least `a>0`, vectors in their projections | `integral_kernel_inner_phaseGroups_eq_zero`; `OperatorBlindSpot` |
| Orthogonal `P,Q`, two uniform visibility bounds with `γ>0`: `‖P-Q‖<1` | `norm_sub_projections_lt_one`; `OperatorGeometry` |
| Representations of `A,A+V`, complementary components cross-separated by `a>‖V‖` | `half_gap_of_spectral_components`; `OperatorMain` (conditional reduction) |
| Self-adjoint `A`, real shift, bounded right inverse into its domain: both inverse identities | `resolvent_right_identity_of_left`; `OperatorResolvent` |
| Any partial `A`, resolvent `R`, `‖VR‖<1`: perturbed resolvent exists with the same domain | `not_mem_spectrum_boundedPerturbation_of_resolvent`; `OperatorResolvent` |
| Self-adjoint `A` and intrinsic PVM: every scalar measure is supported on `operatorSpectrum A` | `proj_ball_eq_zero_of_not_mem_spectrum`, `ae_mem_operatorSpectrum`; `OperatorSupport` |
| Real `λ`, distance at least `δ>0` from `operatorSpectrum A`: bounded two-sided resolvent with norm at most `1/δ` | `exists_resolvent_of_spectrum_separation`; `OperatorInverse` |
| Every perturbed real spectral point has an original spectral point within each radius `δ>‖V‖` | `perturbed_spectrum_approximation`; `OperatorInverse` |

The Step-6 partition differs from the paper's interval mesh: Mathlib's `SimpleFunc.approxOn`
chooses finite nearest points inside each spectral set. Their scaled frequencies keep the gap,
including equality. Pointwise convergence on the spectral set, scalar-measure support there and
norm bound one suffice for dominated convergence. No product spectral measure is introduced.

The conditional assembly does not assume an eigenbasis, finite dimension, norm attainment,
compact resolvent, rank bound or ordered spectral sets. Its missing premises are explicit:
complementary perturbed components and their cross separation. They are not catalog assumptions
and must be derived before any full operator-threshold claim. See `operator-obligations.md`.
