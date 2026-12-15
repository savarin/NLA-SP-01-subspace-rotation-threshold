#!/usr/bin/env bash
# Show that the check is not vacuous: Comparator must accept the Challenge as written, then
# reject it once its statement is changed. The change is read from scripts/negative-control.json.
# The original Challenge and its build are restored on every exit.
set -euo pipefail
cd "$(dirname "$0")/.."

if (( $# > 1 )); then
  echo "Usage: $0 [comparator-config.json]" >&2
  exit 2
fi

CONFIG=${1:-comparator.json}
read -r MODULE THEOREM < <(
  python3 -I - "$CONFIG" <<'CONFIG_PY'
import json
import sys
from pathlib import Path
config = json.loads(Path(sys.argv[1]).read_text())
print(config["challenge_module"], config["theorem_names"][0])
CONFIG_PY
)
CHALLENGE="lean/${MODULE//.//}.lean"
WORK=$(mktemp -d "${TMPDIR:-/tmp}/negative-control-XXXXXX")
rsync --exclude=.env "$CHALLENGE" "$WORK/original.lean"

restore() {
  local result=$?
  trap - EXIT
  rsync --exclude=.env "$WORK/original.lean" "$CHALLENGE"
  echo "Restoring the original Challenge and rebuilding ..."
  if ! lake build "$MODULE" > "$WORK/restore.txt" 2>&1; then
    cat "$WORK/restore.txt"
    result=1
  fi
  rm -rf "$WORK"
  exit "$result"
}
trap restore EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

echo "[1/3] Baseline: Comparator must accept $CONFIG as written"
if ! bash scripts/run_comparator.sh "$CONFIG" > "$WORK/baseline.txt" 2>&1; then
  cat "$WORK/baseline.txt"
  echo "FAIL: baseline Comparator run failed"
  exit 1
fi
if ! grep --exclude=.env -qi "Your solution is okay" "$WORK/baseline.txt"; then
  cat "$WORK/baseline.txt"
  echo "FAIL: baseline did not accept the solution"
  exit 1
fi
echo "      Baseline accepted"

echo "[2/3] Changing the statement of $THEOREM ..."
python3 -I - "$CHALLENGE" scripts/negative-control.json <<'MUTATE_PY'
import json
import sys
from pathlib import Path
path = Path(sys.argv[1])
change = json.loads(Path(sys.argv[2]).read_text())
text = path.read_text()
if text.count(change["before"]) != 1:
    raise SystemExit("Expected exactly one occurrence of the text to change")
path.write_text(text.replace(change["before"], change["after"]))
MUTATE_PY
lake build "$MODULE" > "$WORK/mutated-build.txt" 2>&1 || {
  cat "$WORK/mutated-build.txt"
  exit 1
}

echo "[3/3] Comparator must now reject $THEOREM ..."
STATUS=0
bash scripts/run_comparator.sh "$CONFIG" > "$WORK/mutated.txt" 2>&1 || STATUS=$?
tail -n 8 "$WORK/mutated.txt"
if (( STATUS == 0 )); then
  echo "FAIL: Comparator accepted the changed statement"
  exit 1
fi
if grep --exclude=.env -Fq "Challenge and solution theorem statement do not match: '$THEOREM'" "$WORK/mutated.txt" ||
    grep --exclude=.env -Fxq "FAIL $THEOREM" "$WORK/mutated.txt"; then
  echo "PASS: Comparator rejected the changed statement"
else
  echo "FAIL: no statement-mismatch rejection for the selected theorem"
  exit 1
fi
