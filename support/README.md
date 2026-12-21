# Support

What this result needs beyond the paper, the Lean and the run records, each file named here with what
it is.

- `spectral-port.md`: how `lean/Spectral` was ported from `savarin/lean-spectral-theory` (d19e279, Apache-2.0)
  to this repository's Lean and Mathlib pins, and what the port changed.
- `operator-roots.json`: the 16 declarations whose axioms the operator audit checks: the spectral and Stone
  theorems, the matrix theorems and the operator representation, and the operator steps they rest on (resolvent,
  spectral support and approximation, and three PVM integral facts), with the permitted axioms.

Records written before 2026-12-19 name these two files under `verification/`.

## Differences from the template

- `lean/Spectral`: the spectral and Stone library for unbounded self-adjoint operators, ported as its own Lake
  library; its source and changes are in `spectral-port.md`.
