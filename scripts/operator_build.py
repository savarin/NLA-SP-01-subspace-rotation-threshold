#!/usr/bin/env python3
"""Record a local, four-thread check through the required resource-limited helper."""
import datetime
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent.parent
# The local resource guard: runs one command with four threads, an 8 GiB memory cap and a
# two-hour limit, and prints status lines that start with its own file name.
GUARD = os.environ.get("BUILD_GUARD", "")


def main():
    label, *command = sys.argv[1:]
    if not re.fullmatch(r"[a-z0-9-]+", label) or not command:
        raise SystemExit("usage: operator_build.py <label> <command...>")
    out = ROOT / "notes/builds"
    out.mkdir(parents=True, exist_ok=True)
    if (out / f"{label}.json").exists():
        raise SystemExit("choose a new label; check records are not overwritten")
    if not GUARD:
        raise SystemExit("set BUILD_GUARD to the local resource guard's path")
    helper = Path(GUARD).expanduser()
    cmd = [sys.executable, str(helper), sys.executable,
           str(ROOT / "scripts/operator_command.py"), label, *command]
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    start = time.monotonic()
    result = subprocess.run(cmd, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    elapsed = time.monotonic() - start
    (out / f"{label}.helper.txt").write_text(result.stdout)
    command_output = out / f"{label}.command.txt"
    raw = command_output.read_text() if command_output.exists() else "Command did not start.\n"
    status = [line for line in result.stdout.splitlines() if line.startswith(helper.name + ":")]
    transcript = raw + "\n" + "\n".join(status[-1:]) + "\n"
    (out / f"{label}.txt").write_text(transcript)
    peak = re.search(r"peak ([0-9.]+) GiB", status[-1] if status else "")
    receipt = dict(command=cmd, started_utc=started, exit=result.returncode,
                   elapsed_seconds=elapsed, threads=4,
                   peak_owned_rss_gib_rounded=float(peak[1]) if peak else None,
                   lean_toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                   requested_command=command, command_output=command_output.relative_to(ROOT).as_posix())
    (out / f"{label}.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(transcript, end="")
    print(f"{label}: exit={result.returncode}, elapsed={elapsed:.2f}s")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
