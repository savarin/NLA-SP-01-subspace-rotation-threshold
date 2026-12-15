#!/usr/bin/env python3
"""Audit the block-2 sources and record hashes of the exact checked dependency export.

This is a source/package audit, not a replacement for Lean, NanoDa or statement review.
It never reads .env files. Run after the mutation controls have restored Challenge.
"""
import hashlib
import json
from pathlib import Path
import re
import subprocess

from check_boundary import strip_comments

ROOT = Path(__file__).resolve().parent.parent
BASE = "73e9a6dddfd524f1bb29ded848a7e492afb48bb3"
BLOCK_BASE = "a75b4ae79a45322a356e8e71849537ed96dfbfb2"
MAIN = "b62de3b8623f2ef63ea1cba891cd0c7c9b134033"
MATHLIB = "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"


def command(*args, cwd=ROOT):
    return subprocess.check_output(args, cwd=cwd, text=True).strip()


def digest(path):
    path = Path(path)
    if path.name == ".env":
        raise ValueError(".env files are never read")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def statement(text, name):
    match = re.search(rf"\btheorem\s+{re.escape(name)}\b.*?:=", strip_comments(text), re.S)
    assert match, name
    return match[0]


def main():
    assert Path.cwd() == ROOT
    assert command("git", "branch", "--show-current") == "operator-case"
    assert command("git", "rev-parse", "main") == MAIN
    subprocess.run(["git", "merge-base", "--is-ancestor", BLOCK_BASE, "HEAD"], check=True)
    assert command("git", "rev-parse", "HEAD", cwd=ROOT / ".lake/packages/mathlib") == MATHLIB
    assert (ROOT / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    sources = command("rg", "--files", "lean", "-g", "*.lean", "-g", "!.env", "-g", "!**/.env").splitlines()
    holes = {}
    for name in sources:
        text = Path(name).read_text()
        clean = strip_comments(text)
        assert len(text.splitlines()) <= 10000, name
        assert re.search(r"^module\s*$", clean, re.M), name
        assert not re.search(r"\bnative_decide\b", clean), name
        assert not re.search(r"^\s*(?:(?:public|private)\s+)?axiom\b", clean, re.M), name
        count = len(re.findall(r"\bsorry\b", clean))
        if count:
            holes[name] = count
    targets = json.loads(Path("comparator.json").read_text())["theorem_names"]
    assert len(targets) == 4
    assert holes == {"lean/Challenge.lean": 4}, holes
    challenge = Path("lean/Challenge.lean").read_text()
    solution = Path("lean/Solution.lean").read_text()
    for full in targets:
        name = full.removeprefix("NLA.SP01.")
        assert statement(challenge, name) == statement(solution, name), name
    for name in ("half_gap_threshold", "half_gap_threshold_sharp"):
        for file in ("lean/Challenge.lean", "lean/Solution.lean"):
            original = subprocess.check_output(["git", "show", f"{BASE}:{file}"], text=True)
            assert statement(Path(file).read_text(), name) == statement(original, name), name
    original_files = command("git", "ls-tree", "-r", "--name-only", BASE, "--", "lean/Proof/").splitlines()
    for name in original_files:
        assert Path(name).name != ".env"
        original = subprocess.check_output(["git", "show", f"{BASE}:{name}"])
        assert Path(name).read_bytes() == original, name
    cdefs = strip_comments(challenge).split("section Operators", 1)[1].split(
        "theorem operator_half_gap_threshold", 1)[0].strip()
    sdefs = strip_comments(solution).split("section Operators", 1)[1].split(
        "def OperatorPVM.ofRoot", 1)[0].strip()
    assert cdefs == sdefs
    assert "(∀ EA EB : OperatorPVM E" in cdefs
    assert "(∃ EA EB : OperatorPVM E" in cdefs
    old = json.loads(Path("notes/source-hashes.json").read_text())
    upstream = ROOT.parent / "sources/lean-spectral-theory"
    assert command("git", "rev-parse", "HEAD", cwd=upstream) == old["upstream"]["revision"]
    assert not command("git", "status", "--porcelain", cwd=upstream)
    assert digest("lean/Spectral/LICENSE") == digest(upstream / "LICENSE")
    changed = command("git", "diff", "--name-only", BASE, "--", ".",
                      ":(exclude)**/.env", ":(exclude).env").splitlines()
    untracked = command("git", "ls-files", "--others", "--exclude-standard", "--exclude=.env",
                        "--exclude=**/.env").splitlines()
    markdown = []
    live_names = {"README.md", "STATUS.md", "target.md", "direction.md", "instruction.md", "lists.md"}
    for name in sorted(set(changed + untracked)):
        path = Path(name)
        if path.suffix != ".md" or not path.is_file():
            continue
        lines = path.read_text().splitlines()
        assert len(lines) <= 50, name
        if path.name in live_names:
            assert all(len(line) <= 120 for line in lines), name
        markdown.append(name)
    audit = dict(lean_files=len(sources), changed_markdown_pages=len(markdown), holes=holes, errors=[],
                 selected_matrix_statements_unchanged=True, existing_matrix_proofs_unchanged=True,
                 selected_boundary_statements_identical=True, inline_operator_definitions_identical=True,
                 existence_and_universal_conclusion=True, license_preserved=True, frozen_main=MAIN)
    Path("notes/static-audit-2.json").write_text(json.dumps(audit, indent=2) + "\n")
    old["block_base_revision"] = BLOCK_BASE
    old["lean_sources"] = {name: digest(name) for name in sorted(sources)}
    extra = ["README.md", "notes/operator-roots-2.json", "notes/operator-final-nanoda-2.json",
             "scripts/operator_negative_control.py", "scripts/operator_static_audit.py"]
    old["plumbing"] = {name: digest(name) for name in sorted(set(old["plumbing"]) | set(extra))}
    spec = json.loads(Path("notes/operator-roots-2.json").read_text())
    export = Path(spec["export_file"])
    old["export"] = dict(path=str(export), sha256=digest(export), bytes=export.stat().st_size,
                         roots=len(spec["roots"]))
    checker = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin/nanoda_bin"
    assert digest(checker) == old["nanoda"]["sha256"]
    for item in old["upstream"]["ported_modules"]:
        assert digest(upstream / item["upstream_file"]) == item["upstream_sha256"]
        item["ported_sha256"] = digest(item["ported_file"])
    labels = ["b2-final-build-2", "b2-final-export-2", "b2-final-nanoda-2", "b2-boundary-check",
              "b2-operator-negative-2"]
    evidence = ["notes/static-audit-2.json", "notes/verification-2.md"]
    for label in labels:
        receipt_path = f"notes/builds/{label}.json"
        receipt = json.loads(Path(receipt_path).read_text())
        assert receipt["exit"] == 0, label
        evidence.extend([receipt_path, receipt["command_output"]])
    for name in ("baseline", "threshold-build", "threshold", "universal-build", "universal", "restore"):
        evidence.append(f"notes/builds/b2-control-2-{name}.txt")
    old["evidence_files"] = {name: digest(name) for name in evidence}
    Path("notes/source-hashes-2.json").write_text(json.dumps(old, indent=2) + "\n")
    print(json.dumps(audit, indent=2))
    print(f'Export: {old["export"]["roots"]} roots; {old["export"]["bytes"]} bytes; SHA-256 {old["export"]["sha256"]}')


if __name__ == "__main__":
    main()
