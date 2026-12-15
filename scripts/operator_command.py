#!/usr/bin/env python3
"""Capture one command inside the resource guard's capped process group, in this task's own directory."""
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def main():
    label, *command = sys.argv[1:]
    output = ROOT / "notes/builds" / f"{label}.command.txt"
    with output.open("x") as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    print(f"Task-local command output: {output.relative_to(ROOT)}, exit {result.returncode}")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
