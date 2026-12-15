# Finite spectral approximation: implementation gate

This is an implementation of paper Section 3, Step 6, using the supplied proof route.
No external agent or reviewer was contacted; independent statement review remains pending.

0. Prior work: paper Section 3, Step 6; supplied `PVM.ofReal_norm_sq_integral` and
   `PVM.scalarMeasure_proj`; Mathlib `MeasureTheory/Function/SimpleFuncDense.lean`.
   Its `approxOn_mem` and `tendsto_approxOn` already provide exactly the finite representatives.
1. Failure mode: global pointwise convergence is false if the representatives lie in a proper
   spectral set. For `S={0}`, every approximation is zero, so it cannot converge to `r=1`.
   The proof uses convergence only on `S`: projecting the vector restricts its scalar measure to `S`.
2. Weakest target: two unrelated PVMs, separated Borel sets and vectors in their spectral subspaces.
   This retains the infinite-dimensional difficulty and imposes no perturbation or ordering premise.
3. Existing pieces: the scalar Fourier kernel vanishes at frequencies of modulus at least one;
   PVM integrals have the squared-norm identity. New checked pieces are bounded strong convergence,
   finite phase approximations, cancellation of their finite sums, and dominated convergence.
4. Decision: keep the finite-representative route. A uniform interval-mesh rate is unnecessary:
   finite nearest-point partitions give pointwise convergence and a common norm bound of one.
   The next concrete task is the reciprocal resolvent and the perturbed spectral components,
   not a broader abstraction. See `operator-obligations.md`.

Names and evidence: `PVM.tendsto_phaseApprox`,
`Proof.Operator.integral_kernel_inner_phaseGroups_eq_zero`; final audit roots and replay in
`operator-roots.json` and `verification.md`.
