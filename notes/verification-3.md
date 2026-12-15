# Block 3 verification — 2026-12-14 PST

No Lean source or theorem statement changed from `3013a78`. The same four Comparator targets remain:
`NLA.SP01.half_gap_threshold`, `half_gap_threshold_sharp`, `operator_half_gap_threshold`,
and `operator_half_gap_threshold_sharp` (all in namespace `NLA.SP01`).

`comparator.json` now sets `enable_nanoda: true`. `scripts/run_comparator.sh` uses `elan which lean`
to prepend the pinned toolchain's binary directory, exactly as the SP-02 wrapper does.
The actual Comparator transcript confirms **NanoDa accepts**, **Lean's default kernel accepts**,
and **Your solution is okay!** for the four selected targets together.

| Check | Result | Seconds | Peak GiB |
| --- | --- | --- | --- |
| `b3-comparator` | both kernels accept all four targets | 108.64 | 3.5 |
| `b3-boundary-check` | schema/imports/axioms accepted; both modules build | 8.40 | 1.6 |
| `b3-paper-build` | three pdfLaTeX passes and BibTeX; 12-page PDF | 4.53 | 0.1 |

All ran through the resource guard: four threads, an 8 GiB memory cap, a two-hour limit.
Times include launch/cleanup; memory is sampled owned-process RSS rounded to 0.1 GiB.
Comparator ran locally on macOS with `LOCAL=1`; Linux sandboxed Palomar preflight remains pending.

The paper's matrices-only claims in the introduction and operator-section comment/summary are corrected.
All seven operator steps have `\lean{...}` references. `reviews/README.md` lists both presentation changes
and distinguishes them from the earlier audits. No mathematics or other proof text changed: removing
only the scope sentences, comments and Lean annotations reproduces the previous text.
The user-supplied registry abstract matches parsed YAML and the README paragraph word for word.

The PDF was compiled in a temporary folder (`sp01-operator-paper-*`) outside the workspace; only the finished
PDF was copied back. The temporary directory and LaTeX by-products were removed. The final TeX pass
has no warnings or overfull boxes. All 12 pages were rendered and visually checked in two contact sheets;
pages 8, 10 and 12 were additionally inspected at full size. Source/PDF hashes: `source-hashes-3.json`.
Raw commands, receipts, text extraction and page PNGs are kept locally under `notes/builds/b3-*` (not published).

Reproduce from the working copy with fresh immutable labels/prefixes:

    LOCAL=1 python3 scripts/operator_build.py compare-again bash scripts/run_comparator.sh
    python3 scripts/operator_build.py paper-again python3 scripts/rebuild_operator_paper.py paper-again
    python3 scripts/operator_build.py boundary-again python3 scripts/check_boundary.py
    python3 scripts/check_operator_records.py paper-again

All 52 Lean sources match block 2's hashes: zero admitted proofs in Solution/proof/library files;
Challenge retains its four deliberate placeholders. Only `propext`, `Classical.choice`, `Quot.sound`.
The 21-root, 62,831-declaration proof audit from `verification-2.md` remains applicable unchanged.
The workspace checker reports unrelated findings and none naming this task; direct changed-page limits pass.
No push, publication, submission or outside contact occurred. `main` remains at the submitted `b62de3b`.
