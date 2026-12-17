#!/usr/bin/env python3
"""Comparator must reject weakening the operator threshold and its universal quantifier.

Usage, from the repository root: python3 scripts/checks/operator_negative_control.py
(on macOS with LOCAL=1, as for scripts/run_comparator.sh). It changes the operator theorem in
lean/Challenge.lean twice, d / 2 to d and for-all to exists, and requires Comparator to reject each.
The original Challenge bytes and its build are restored on every exit.
"""
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TARGET = "NLA.SP01.operator_half_gap_threshold"


def main():
    if len(sys.argv) != 1:
        raise SystemExit("usage: python3 scripts/checks/operator_negative_control.py")
    challenge = ROOT / "lean/Challenge.lean"
    original = challenge.read_bytes()
    text = original.decode()
    mutations = {
        "threshold": (
            "(∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) → ‖V‖ < d / 2 →",
            "(∀ s ∈ σ, ∀ t ∈ τ, d ≤ |s - t|) → ‖V‖ < d →"),
        "universal": (
            "          (∀ EA EB : OperatorPVM E, EA.Represents A →",
            "          (∃ EA EB : OperatorPVM E, EA.Represents A →"),
    }
    for before, _after in mutations.values():
        if text.count(before) != 1:
            raise SystemExit("Expected exactly one occurrence of each operator mutation")
    with tempfile.TemporaryDirectory(prefix="operator-control-") as scratch:
        env = dict(os.environ, TMPDIR=scratch)

        def run(tag, command):
            result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True)
            raw = result.stdout + result.stderr
            print(f"{tag}: exit {result.returncode}", flush=True)
            if result.returncode and (tag in ("baseline", "restore") or tag.endswith("-build")):
                print(raw[-2000:], flush=True)
            return result.returncode, raw

        try:
            status, raw = run("baseline", ["bash", "scripts/run_comparator.sh"])
            if status or "Your solution is okay" not in raw:
                raise SystemExit("FAIL: Comparator baseline did not accept all selected targets")
            for name, (before, after) in mutations.items():
                challenge.write_text(text.replace(before, after))
                status, raw = run(f"{name}-build", ["lake", "build", "Challenge"])
                if status:
                    raise SystemExit(f"FAIL: {name} mutation did not elaborate")
                status, raw = run(name, ["bash", "scripts/run_comparator.sh"])
                expected = f"Challenge and solution theorem statement do not match: '{TARGET}'"
                expected_definition = (
                    "Const does not match between challenge and target "
                    "'NLA.SP01.operatorHalfGapStatement'")
                if status == 0 or not (expected in raw or expected_definition in raw or
                                       f"FAIL {TARGET}" in raw):
                    raise SystemExit(f"FAIL: {name} mutation lacked a target-statement rejection")
                print(f"PASS: Comparator rejected operator {name} weakening", flush=True)
        finally:
            challenge.write_bytes(original)
            status, _raw = run("restore", ["lake", "build", "Challenge"])
            if status or challenge.read_bytes() != original:
                raise SystemExit("FAIL: restoring the original Challenge")
            print("PASS: original Challenge bytes and build restored", flush=True)


if __name__ == "__main__":
    main()
