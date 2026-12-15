# Operator formalization notes

- `spectral-port.md`: upstream provenance, compatibility changes and verification scope.
- `operator-statement.md`: catalog-to-Lean definition and quantifier comparison, before operator proofs.
- `operator-proof-map.md`, `operator-obligations.md`, `operator-route.md`: checked pieces and the next task.
- `verification-3.md`, `source-hashes-3.json`, `paper-audit-3.json`: current record synchronization and checks.
- `verification-2.md`, `operator-roots-2.json`, `source-hashes-2.json`: full operator proof and its 21-root audit.
- `verification.md`, `operator-roots.json`, `source-hashes.json`: historical block 1 records.
- `builds/`: numbered check transcripts (`.txt`) and timing receipts (`.json`), kept locally and
  not published (see `.gitignore`).
  Commands run through the required four-thread, 8 GiB, two-hour helper.

`scripts/operator_build.py <label> <command...>` records a helper run in `builds/`.
The helper's peak is sampled total RSS of its owned process group, rounded to 0.1 GiB.
Elapsed seconds include the helper's launch and cleanup. Cached Mathlib jobs are not fresh builds.

The shared helper uses second-resolution log names. One export run's helper transcript contained
another job's output. From `spectral-representation-01` onward, `operator_command.py` captures the
actual command in a task-local `.command.txt`; `.helper.txt` retains the helper's raw output.
The main `.txt` joins the task-local output with our helper's final resource/cleanup status.
