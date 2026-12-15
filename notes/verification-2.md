# Block 2 verification — 2026-12-14 PST

All four Comparator targets in namespace `NLA.SP01` are checked:
`half_gap_threshold`, `half_gap_threshold_sharp` (original matrix results),
`operator_half_gap_threshold`, `operator_half_gap_threshold_sharp` (full operator results).
The threshold covers arbitrary complex Hilbert spaces, unbounded self-adjoint `A`, any closed
nonempty split and any positive lower gap bound. Both representing PVMs exist and **every** pair
satisfies the bound. Sharpness transports the original two-dimensional matrix example, for every pair.
Claude reviewed boundary fidelity (user relay); the user requested the universal strengthening.

| Check / transcript under `notes/builds/` | Result | Seconds | Peak GiB |
| --- | --- | --- | --- |
| `b2-final-build-2` | 6,620 jobs; own build artifacts removed first | 42.43 | 4.3 |
| `b2-final-export-2` | 21 roots; 451,088,721-byte dependency export | 28.13 | 4.0 |
| `b2-final-nanoda-2` | 62,831 declarations; strict replay accepted | 10.84 | 1.2 |
| `b2-boundary-check` | four targets; schema, imports and axioms accepted | 9.13 | 1.6 |
| `b2-operator-negative-2` | baseline accepted; both mutations rejected; restored | 195.25 | 3.5 |

Each row has a JSON receipt and task-local `.command.txt`; the control's full child transcripts
are `b2-control-2-*.txt`. Comparator's default kernel accepted all four targets (`LOCAL=1`, macOS).
Its NanoDa flag remains disabled; the separate strict NanoDa 0.4.31 replay above checks all 21 roots
in `operator-roots-2.json`, permitting exactly `propext`, `Classical.choice`, `Quot.sound`.
Both operator mutations were rejected at the inline `NLA.SP01.operatorHalfGapStatement` definition.
The first control runner expected theorem-level errors only; its failed receipt is retained.

All commands ran through the resource guard, with four threads, an 8 GiB memory cap and a two-hour limit.
Peak is sampled total owned-process RSS rounded to 0.1 GiB; elapsed includes launch and cleanup.
The Mathlib cache was retained. Pins: Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
All 52 project Lean files declare `module` and have fewer than 10,000 lines. Solution/proof/library files
have zero admitted proofs, `native_decide` uses or custom axioms. Challenge has four deliberate
placeholders, exactly one per target. Original matrix statements and eight proof files are unchanged.
The final build has only existing matrix Sharpness style warnings and deliberate Challenge placeholders.

`source-hashes-2.json` fingerprints sources, pins, tools, configs, evidence and the export.
`static-audit-2.json` records boundary identity, file limits, existence/universality and the frozen main.
Reproduce from the working copy with fresh labels (existing receipts are never overwritten):

    python3 scripts/operator_build.py rebuild lake build Proof.OperatorChecks Spectral.AxiomCheck Spectral.BoundaryCheck Challenge
    python3 scripts/operator_build.py reexport python3 scripts/operator_export.py notes/operator-roots-2.json
    python3 scripts/operator_build.py replay lake env nanoda_bin notes/operator-final-nanoda-2.json
    python3 scripts/operator_build.py boundary python3 scripts/check_boundary.py
    python3 scripts/operator_build.py negative python3 scripts/operator_negative_control.py control-again
    python3 scripts/operator_static_audit.py

These are local checks, not Linux Palomar preflight, its protected full run or catalog promotion.
No push, submission, publication or outside contact occurred. `main` remains at `b62de3b`.
The workspace file checker reports unrelated findings; none name this task. The direct audit checks
all project Lean files and changed Markdown, because the workspace checker skips cloned `work/` trees.
