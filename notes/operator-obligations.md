# Next block: identify the perturbed projection window

The full `NLA.SP01.operatorHalfGapStatement` is open. Do not promote the catalog status.
Start with `BLUEPRINT.md`, `operator-statement.md`, then the checked conditional assembly
`Proof.Operator.half_gap_of_spectral_components` in `lean/Proof/OperatorMain.lean`.

Completed in block 1: quantitative spectral resolvents, both inverse identities, Neumann stability,
scalar-measure support and `Proof.Operator.perturbed_spectrum_approximation` in `OperatorInverse.lean`.
The last theorem gives an original spectral point within every radius `δ>‖V‖` of a perturbed one.

1. Given the closed nonempty split `σ∪τ`, turn that approximation into containment of the
   perturbed real spectrum in the two closed `‖V‖` neighborhoods. On the real line, closed
   nonempty sets have nearest points; alternatively use the `infDist` characterization.
   No compactness of the spectrum, discrete spectrum or eigenbasis premise may be added.
2. Use `Proof.Operator.ae_mem_operatorSpectrum` for the original and perturbed PVMs to prove
   that the original two spectral projections and the two perturbed neighborhood projections
   each sum to identity. The original gap and `‖V‖<d/2` make both unions disjoint.
3. Prove the two cross gaps are at least `a=d-‖V‖>‖V‖`. Identify the perturbed `σ`-neighborhood
   projection with the open `d/2` window. Equality is only needed almost everywhere for every
   scalar measure. `PVM.integral_apply_congr_ae`, `PVM.integral_simpleFunc`, and
   `PVM.simpleIntegral_piecewise_const` give projection equality from indicator equality.
4. Invoke `half_gap_of_spectral_components`. Transport the library measures to the inline
   boundary `OperatorPVM` using the checked conversions in `Solution.lean`. Produce both
   measures in the conclusion. Add an operator theorem to Challenge/Solution and Comparator
   only after its proof is complete; every missing component premise must be discharged.
5. Record the matrix-to-operator sharpness bridge if the final operator boundary advertises
   the optimal constant. Existing matrix sharpness is intact and selected by Comparator.
6. Obtain independent statement review and the complete Linux Palomar preflight when authorized.
   This local block does not constitute either of those checks.

Build only through `scripts/operator_build.py <new-label> <command...>` from the working copy;
it calls the resource guard named by `BUILD_GUARD`, captures task-local output and records resources. Do not
run Lean/Lake directly. Source changes after an export require another export and replay.
At block end commit on `operator-case`, write the next parent `progress-<n>.md`, and stop.
