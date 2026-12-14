# Reviews

Audits of the written proof in `paper/`. Catalogs and registries ask who checked the
argument; this folder is the answer.

One file per audit, named `<yyyy-mm-dd>-<reviewer>.md`. Each says, in this order:

1. **Verdict**, in one line: correct, correct after fixes, or gap found.
2. **What was read**: the file, its revision and its SHA-256.
3. **Who**: the reviewer, and whether they took any part in writing the text they checked.
4. **What was checked**, step by step, and how: by hand, numerically, or in Lean.
5. **What was not checked**, said plainly.

An example verdict line:

> Correct. Read `paper/paper.tex` at `1b4fde1` (SHA-256 `3f2a…`); every step re-derived by hand;
> the remark in Section 3 not checked.

## Audits in this folder

The audits covered three revisions of the paper. The final paper is `paper/paper.tex`, 774 lines, 12 pages,
SHA-256 `c294f12a7a560a75e05c810295365da2c9e903c1d974c0417db579ab8d3adbf3`.

| Audit | Revision read | Scope | Verdict |
|---|---|---|---|
| [AI referee](2026-12-12-independent-ai-referee.md), 12-12 | first draft before its fixes: 338 lines, 5 pages, SHA-256 `1ef08418…` | the argument as then written, before the unbounded-operator argument (now Section 3) was expanded | correct; seven presentation fixes, applied in commit ff6d63f |
| [AI mathematics check](2026-12-13-ai-mathematics-check.md), 12-13, by the agent that assembled the revision | merged revision: 725 lines, 11 pages, SHA-256 `b300f35c…` | every derivation, the unbounded case included | correct |
| [AI reader test, round one](2026-12-13-ai-reader-test-round-one.md), 12-13, by the same agent | the merged revision | whether a reader can follow every step | six steps the reader had to supply; all addressed in the round-two revision |
| [AI reader test 1](2026-12-13-ai-reader-test-1.md), 12-13 | round-two revision: 778 lines, 12 pages, SHA-256 `6a873d67…` | the whole paper and the ten revised passages | pass, zero marks |
| [AI reader test 2](2026-12-13-ai-reader-test-2.md), 12-13 | the same round-two revision | the whole paper and the 18 changed passages | pass, zero marks |

The round-two revision and the final paper have identical text: the final removes four `\newpage` lines. All
audits are informal reviews by AI agents; no human expert has reviewed any revision.

The audited revisions are kept byte for byte in [revisions/](revisions/): `merged-b300f35c.tex` and
`round-two-6a873d67.tex`, so each hash above can be checked. The first draft the AI referee read was not kept;
its hash is recorded in that audit.
