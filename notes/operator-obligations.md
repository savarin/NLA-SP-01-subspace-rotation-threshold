# Block 2 completion and remaining verification

The full operator threshold and operator sharpness now have Lean proofs in `lean/Solution.lean`:
`NLA.SP01.operator_half_gap_threshold` and `NLA.SP01.operator_half_gap_threshold_sharp`.
Both are selected by Comparator alongside the unchanged matrix targets.

The threshold conclusion now asserts existence of both PVMs and the bound for **every** representing pair.
Claude's statement review, relayed by the user, confirms the boundary definitions and its generality.
The user explicitly requested and approved this stronger conclusion. See `operator-statement.md`.

Completed former obligations:

1. `Proof.Operator.perturbed_spectrum_subset_neighborhoods`: closed `‖V‖` neighborhoods of the two components.
2. `PVM.proj_eq_one_of_ae_mem` and scalar support: both pairs of component projections sum to identity.
3. `cross_gap_closedNeighborhood`: cross gaps at least `d-‖V‖>‖V‖`.
4. `mem_openNeighborhood_iff_on_neighborhoods`: open half-gap window equals the chosen closed
   neighborhood on perturbed spectral support. Scalar-a.e. projection congruence gives operator equality.
5. `Proof.Operator.half_gap_threshold`: discharges every premise of the conditional score assembly.
6. `operatorSpectrum_fullOperator`, `matrixOperator_proj_eq`: the matrix/operator bridge preserves
   resolvent spectrum, Borel projections and norm; the existing matrix example gives operator sharpness.

No mathematical component premise remains open for the selected operator results.
Proof verification: `verification-2.md`; enabled two-kernel Comparator and paper records: `verification-3.md`.
Linux Palomar preflight, the protected full run and catalog promotion remain separate, unperformed steps.
Nothing may be pushed, published, submitted or sent outside without the user's authorization.

Build only through `scripts/operator_build.py <new-label> <command...>` from the working copy.
It invokes the resource guard named by `BUILD_GUARD`, captures task-local output and records resources.
After any source change, rebuild, export the updated dependency closure, and replay NanoDa again.
