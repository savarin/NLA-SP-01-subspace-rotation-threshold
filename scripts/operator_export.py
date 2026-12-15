#!/usr/bin/env python3
"""Export precisely the recorded operator audit roots; run this script through the resource guard."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def main():
    spec_path = sys.argv[1] if len(sys.argv) > 1 else "notes/operator-roots.json"
    spec = json.loads((ROOT / spec_path).read_text())
    output = ROOT / spec["export_file"]
    command = ["lake", "env", "leanexport", *spec["modules"], "--", *spec["roots"]]
    with output.open("wb") as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream)
    print(f"Exported {len(spec['roots'])} roots to {spec['export_file']}; "
          f"{output.stat().st_size} bytes; exit {result.returncode}")
    return result.returncode


if __name__ == "__main__":
    raise SystemExit(main())
