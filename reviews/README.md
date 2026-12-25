# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer. Each file name gives the date, AI or human, and the kind of check:
`2026-12-13-ai-reader-test-1.md`.

## Audits in this folder

Informal AI audits; no human expert review is claimed.

The paper before block 3 (`3013a78`) had 774 lines and 12 pages, SHA-256
`c294f12a7a560a75e05c810295365da2c9e903c1d974c0417db579ab8d3adbf3`.

| Audit | Read | Verdict |
|---|---|---|
| [AI referee](2026-12-12-ai-referee.md) | first draft, 338 lines: the argument before the expanded Section 3 | correct; seven fixes applied |
| [Mathematics check](2026-12-13-ai-mathematics-check.md) | merged, 725 lines: every derivation, including operators | correct |
| [Reader round one](2026-12-13-ai-reader-test-round-one.md) | merged revision: reader-supplied steps | six passages revised |
| [Reader test 1](2026-12-13-ai-reader-test-1.md) | round two, 778 lines: the paper and ten revised passages | pass, zero marks |
| [Reader test 2](2026-12-13-ai-reader-test-2.md) | the same round two: the paper and eighteen changed passages | pass, zero marks |

The mathematics checker and round-one reader were the agent that assembled the merged revision.
The two round-two reader tests were independent. Those audits covered the revisions they identify.
Round two and the paper before block 3 had identical text except for four removed `\newpage` commands.
The first referee's fixes were applied in `ff6d63f`; its first-draft hash is in that audit.

Audited snapshots are preserved byte for byte in [revisions/](revisions/):
`merged-b300f35c.tex` and `round-two-6a873d67.tex`. The first draft was not retained.

## What changed since the last audit

1. Updated the Lean scope in the introduction and the unbounded-section comment and summary:
   matrices and possibly unbounded self-adjoint operators, including sharpness and the universal PVM bound.
2. Added `\lean{...}` file references to all seven unbounded-operator steps, matching `BLUEPRINT.md`.
3. AI disclosure (2026-12-15): "Claude Opus 5.5 and GPT 6.1 Sol formalize it in Lean", naming both agents.

No mathematics or other proof text changed: after removing those scope statements, the disclosure edit,
the preprint line, comments and Lean annotations, the source matches `3013a78`. Check: [paper-audit-3.json](https://github.com/savarin/NLA-SP-01-subspace-rotation-threshold/blob/a793523/notes/paper-audit-3.json) (items 1-2).
Until 24 December 2026 the source had 790 lines, the rebuilt PDF 12 pages, and TeX SHA-256
`b0a429f554723860e9aa63850e9ff03ff5325e08ec0a69a5ff5863352d2cd47e`.
All pages were rendered and visually checked; final LaTeX has no warnings.
These record updates were not part of the earlier informal mathematical audits.

On 20 December 2026 the files `paper/paper.tex` and `paper/paper.pdf` became `paper/preprint.tex` and
`paper/preprint.pdf`, and page one's foot gained one line: "Preprint, 15 December 2026. Not peer reviewed." Audits
name the paper by its old file name.

On 24 December 2026 the Context gained one sentence citing Seelmann's 2021 paper and the catalog's rank-two case,
and page one's date became 24 December 2026; the mathematics is unchanged.

## Cited files kept elsewhere

| SHA-256 | File | Where |
|---|---|---|
| `1ef08418…` | the referee's snapshot of `paper/paper.tex` before its seven presentation fixes, 338 lines ([referee](2026-12-12-ai-referee.md)) | lost: kept only in a temporary working folder, cleared on 17 December 2026 |
| `13841b97…` | the PDF built from that snapshot ([referee](2026-12-12-ai-referee.md)) | lost: kept only in a temporary working folder, cleared on 17 December 2026 |
