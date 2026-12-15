# Block 1 verification — 2026-12-14 PST

Scope: the ported spectral/Stone capstones, the original matrix threshold and sharpness,
and operator foundations including quantitative resolvents and a conditional half-gap assembly.
**The full catalog operator half-gap theorem is still open. Independent statement review is pending.**

The exact 16 replay roots are in `operator-roots.json`; Lean axiom queries are in
`lean/Proof/OperatorChecks.lean` and `lean/Spectral/AxiomCheck.lean` (paths from the project root).
All use only `propext`, `Classical.choice`, `Quot.sound`. Strict NanoDa 0.4.31 accepted
**62,779 declarations with no errors**, allowing exactly those three axioms.

| Check / transcript under `notes/builds/` | Result | Seconds | Peak GiB |
| --- | --- | --- | --- |
| `final-build-2` | 6,610 jobs; own build artifacts removed first | 28.22 | 4.5 |
| `final-export-2` | 16 roots; 450,068,648-byte dependency export | 25.79 | 4.0 |
| `final-nanoda-2` | strict independent replay accepted | 9.67 | 1.3 |
| `boundary-check-2` | schema, Mathlib-only Challenge and matrix axioms accepted | 6.99 | 1.6 |
| `negative-control` | baseline accepted; weakened threshold rejected; Challenge restored | 131.81 | 3.4 |

Each row has a JSON receipt and a `.command.txt` captured inside this task. The helper's
peak is sampled total owned-process RSS rounded to 0.1 GiB; elapsed time includes helper cleanup.
All runs use the resource guard: `LEAN_NUM_THREADS=4`, an 8 GiB memory cap and a two-hour limit.
The Mathlib cache was retained. These are local macOS checks, not the Linux Palomar preflight
or its full 16-core, 5.5-hour check. Both protected checks remain pending for the completed target.

`static-audit.json`: all 47 Lean files declare `module` and are below 10,000 lines.
No proof file has `sorry`, `native_decide` or a custom axiom. Challenge keeps its two existing
intentional matrix placeholders; no new operator placeholder or Comparator target was added.
The selected matrix statements and all existing matrix proof files are byte-identical to the base.
The inline operator definitions in Challenge and Solution match exactly. The Apache license is unchanged.
The fresh build has only the original matrix Sharpness style warnings and intentional Challenge holes.

`source-hashes.json` identifies every Lean source, pins, scripts, upstream correspondence and the export.
Reproduction from the working copy, using fresh labels (receipts are never overwritten):

    python3 scripts/operator_build.py rebuild lake build Proof.OperatorChecks Spectral.AxiomCheck Spectral.BoundaryCheck Challenge
    python3 scripts/operator_build.py export-again python3 scripts/operator_export.py
    python3 scripts/operator_build.py replay lake env nanoda_bin notes/operator-final-nanoda.json
    python3 scripts/operator_build.py boundary-again python3 scripts/check_boundary.py

The exact checker executable and commands are also in the receipts. For negative control,
set `LOCAL=1` and `TMPDIR` to a folder inside this working copy, then run its script through the helper.
`tools/check_repo.py` reports unrelated workspace findings; none name this task. Direct checks enforce
changed Markdown and all project Lean files because the workspace checker skips cloned `work/` trees.
