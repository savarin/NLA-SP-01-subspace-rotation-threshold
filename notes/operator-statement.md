# Operator statement: catalog correspondence

Design recorded before new operator proofs, 2026-12-14. Updated after block 2:
Claude reviewed the statement (user relay, block 2); the full theorem now has a Lean proof.
Source: local OpenProblemsInNLA `eigenvalues-and-inverse-problems/SP-01/README.md`,
and this repository's `paper/paper.tex`, Section 3 (seven operator steps).

| Catalog words | Intended Lean definition and assumptions |
| --- | --- |
| complex Hilbert space | `E` with `NormedAddCommGroup`, `InnerProductSpace ℂ`, `CompleteSpace` |
| separable | no separability premise: the theorem may cover every Hilbert space |
| possibly unbounded `A` | `A : E →ₗ.[ℂ] E`, with an actual submodule `A.domain` |
| self-adjoint | Mathlib `IsSelfAdjoint A`, equality with the densely defined adjoint |
| bounded self-adjoint `V` | `V : E →L[ℂ] E`, `IsSelfAdjoint V`; its norm is the operator norm |
| `A + V` | `boundedPerturbation A V`, domain **exactly** `A.domain`, value `A x + V x` |
| real spectrum of `A` | `operatorSpectrum A`: real parameters without a bounded two-sided inverse |
| inverse of `A - λ` | bounded `R` maps every vector into `A.domain`; both inverse identities hold |
| `σ(A) = σ ∪ Σ` | `operatorSpectrum A = σ ∪ τ`, both sets nonempty and closed |
| gap `d > 0` | `0 < d`, `∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|` |
| spectral projection measure | inline `OperatorPVM`: orthogonal projections, identity mass, strong countable additivity |
| `E_A` | `OperatorPVM.Represents`: scalar measures, exact second-moment domain, first moment of `A` |
| open `d/2` window | existing `openNeighborhood σ (d / 2)`, existential distance strictly below `d/2` |
| `P`, `Q` | `EA.proj σ`, `EB.proj (openNeighborhood σ (d / 2))` |
| conclusion | both representing measures exist; **every** representing pair has projection difference norm `< 1` |

Quantifiers: every Hilbert space, every self-adjoint partial operator, every bounded
self-adjoint perturbation, every closed split, every positive lower gap bound, and
every perturbation of norm strictly below half that bound. No finite dimension,
compact resolvent, eigenbasis, rank bound, ordered sets or bounded spectrum premise.
Using any positive lower bound is stronger than using the exact distance: take `d`
equal to the catalog distance to recover its statement. Interlacing is allowed.

Nonvacuity: the conclusion **produces** representing `EA` and `EB`
and also asserts the norm inequality for **every** representing pair, as Claude requested.
The ported `spectral_theorem_intrinsic` gives existence and Borel uniqueness for `A`.
Paper Step 1 proves self-adjointness of `boundedPerturbation A V`, with no extra
premise, and hence existence for `B`. The checked argument applies to every representing pair.
The port's intrinsic representation is equivalent to the coordinate spectral integral
(`PVM.represents_iff_unboundedIntegral_eq`), so its moment formulation does not weaken `E_A`.

The resolvent definition is checked against scalar spectral support and the bounded-matrix spectrum;
`matrixOperator_proj_eq` identifies all Borel projections. Claude confirmed boundary definition fidelity.
The existing matrix threshold and sharpness statements are retained unchanged. Matrix sharpness
supplies the operator upper obstruction through the checked matrix/operator bridge.

The selected operator sharpness theorem gives, for every `d>0`, an example on complex Euclidean
2-space with closed nonempty components, gap at least `d`, and `‖V‖=d/2`. Both PVMs exist and
**every** representing pair has projection difference norm one. It is the original matrix example.
