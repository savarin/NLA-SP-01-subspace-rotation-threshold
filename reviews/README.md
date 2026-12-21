# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the argument;
this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-ai-<kind>[-<n>].md` after what was checked, not the tool that
ran it (`2026-12-13-ai-reader-test-1.md`). The kinds: `referee` (the written proof, line by line),
`mathematics-check` (every derivation of the paper), `reader-test` (a fresh reader of the paper),
`statement-review` (the Lean statement against the problem), `lean-review` (the Lean proof's structure)
and `records-audit` (the public records). A human audit uses `human` in place of `ai`. Anything else an
audit produced or read, such as parts, input lists or scripts, goes in a folder of the same name beside
it, `2026-12-13-ai-reader-test-1/`. Each audit says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256. If that revision is not a commit of
   this repository, keep a byte-for-byte copy in `revisions/`, so anyone can check the hash. A cited
   file that is someone else's is linked at a fixed commit instead; one that is lost, or must not be
   published, says so with its reason. Both go in a `| SHA-256 | File | Where |` table under
   `## Cited files kept elsewhere`, after this folder's other sections.
3. **Who**: the reviewer as the subject, by model or name ("GPT 6.1 Sol read…"), and whether they
   took any part in writing the text they checked.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

After the audits, list what changed in the paper since the last one, so that no audit is credited
with text it never read. A record kept in `revisions/` beside the copies, such as the author's notes on
what changed between readings or the list of files a reader was given, is listed under
`## Records kept with the revisions`, one line each: `` - `revisions/<file>`: what it is ``.

An example verdict line:

> Correct. Read `paper/preprint.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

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
The current source has 790 lines; the rebuilt PDF has 12 pages. Current TeX SHA-256:
`b0a429f554723860e9aa63850e9ff03ff5325e08ec0a69a5ff5863352d2cd47e`.
All pages were rendered and visually checked; final LaTeX has no warnings.
These record updates were not part of the earlier informal mathematical audits.

On 20 December 2026 the files `paper/paper.tex` and `paper/paper.pdf` became `paper/preprint.tex` and
`paper/preprint.pdf`, and page one's foot gained one line: "Preprint, 15 December 2026. Not peer reviewed." Audits
name the paper by its old file name.

## Cited files kept elsewhere

| SHA-256 | File | Where |
|---|---|---|
| `1ef08418…` | the referee's snapshot of `paper/paper.tex` before its seven presentation fixes, 338 lines ([referee](2026-12-12-ai-referee.md)) | lost: kept only in a temporary working folder, cleared on 17 December 2026 |
| `13841b97…` | the PDF built from that snapshot ([referee](2026-12-12-ai-referee.md)) | lost: kept only in a temporary working folder, cleared on 17 December 2026 |
