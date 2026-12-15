# Block 2: spectral windows and universal spectral measures

Coordinator/worker: Codex, directed by the user. Reviewer: Claude, review relayed by the user on 2026-12-14.
The user explicitly approved continuing the recorded spectral-window route and requested the universal bound.
No outside contact or delegation is involved.

0. Prior work: paper Section 3, Steps 2 and 7; `OperatorInverse.lean`, `OperatorMain.lean`;
   Mathlib's real nearest-point theorem `IsClosed.exists_infDist_eq_dist` and continuous `infDist`.
1. Endpoint failure to avoid: at perturbation norm `d/2`, both components can meet at the excluded
   midpoint. Keep closed neighborhoods at radius `‖V‖`, strict smallness, and an open `d/2` window.
   Test instance: original spectrum `{0,d}`, perturbed spectrum `{d/2}` at equality.
2. Weakest target: a two-closed-set geometric localization on the real line and projection equality
   from scalar almost-everywhere membership. This keeps all unbounded-operator assumptions in
   the already checked resolvent approximation; no discrete-spectrum premise is introduced.
3. Existing pieces: spectral approximation, scalar support, blind spot, uniform projection geometry
   and conditional assembly. New task: complementary neighborhood projections and their cross gaps.
4. Decision: execute the approved route. Use `infDist` neighborhoods (closed by continuity),
   real nearest points for cross gaps, and scalar-a.e. indicator congruence for projections.
   Then transfer the bound to every representing pair using Borel uniqueness.

Statement review: Claude found the definitions faithful, with greater generality in the Hilbert space
and lower gap bound. Requested conclusion: existence of both measures **and** the norm bound for
all representing pairs. The block implements this strengthening before adding the selected theorem.
Sharpness uses the same diagonal midpoint example on a concrete complex Hilbert space.
