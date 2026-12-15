#!/usr/bin/env python3
"""Check the block-3 paper/registry synchronization without changing mathematical sources."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
BASE = "3013a78cb65cac35a9b0e3b86ec3c0040dba5e4b"
MAIN = "b62de3b8623f2ef63ea1cba891cd0c7c9b134033"
SCOPE = [
    ("The Lean proof covers Hermitian matrices, the finite-dimensional setting of the question.",
     "The Lean proof covers Hermitian matrices and self-adjoint operators on arbitrary complex Hilbert spaces,\n"
     "including unbounded operators, and proves sharpness of the half-gap threshold."),
    ("The Lean formalization covers matrices only.",
     "The Lean formalization covers these steps for possibly unbounded\n"
     "self-adjoint operators, constructs both spectral measures, and proves the bound for every representing pair.")]


DISCLOSURE = ("Claude Opus~5.5 formalizes it in Lean.",
              "Claude Opus~5.5 and GPT~6.1 Sol formalize it in Lean.")  # 12-15: both agents named


def digest(path):
    path = Path(path)
    assert path.name != ".env"
    return hashlib.sha256(path.read_bytes()).hexdigest()


def normalize_paper(text):
    for old, new in SCOPE:
        text = text.replace(old, "[LEAN SCOPE]").replace(new, "[LEAN SCOPE]")
    text = re.sub(r"(?m)(?<!\\)%.*$", "", text)
    text = re.sub(r"\\lean\{[^}]+\}", "", text)
    return " ".join(text.split()).replace(DISCLOSURE[1], DISCLOSURE[0])


def main():
    assert Path.cwd() == ROOT
    assert subprocess.check_output(["git", "branch", "--show-current"], text=True).strip() == "operator-case"
    assert subprocess.check_output(["git", "rev-parse", "main"], text=True).strip() == MAIN
    old = json.loads(Path("notes/source-hashes-2.json").read_text())
    for path, expected in old["lean_sources"].items():
        assert digest(path) == expected, path
    baseline = subprocess.check_output(["git", "show", f"{BASE}:paper/paper.tex"], text=True)
    paper = Path("paper/paper.tex").read_text()
    assert normalize_paper(baseline) == normalize_paper(paper)
    section = paper.split(r"\section{Unbounded operators}", 1)[1].split(r"\section{Open questions}", 1)[0]
    pieces = re.split(r"\\medskip\\noindent\\textbf\{Step ([1-7])\.", section)
    steps = {}
    for i in range(1, len(pieces), 2):
        refs = re.findall(r"\\lean\{([^}]+)\}", pieces[i + 1])
        assert refs and all(Path("lean", path).is_file() for path in refs)
        steps[pieces[i]] = refs
    assert len(steps) == 7
    abstract = Path("notes/registry-abstract.txt").read_text().rstrip("\n")
    yaml_description = json.loads(subprocess.check_output(
        ["ruby", "-ryaml", "-rjson", "-e",
         'print JSON.generate(YAML.load_file("formalization.yaml").dig("project", "description"))'], text=True))
    assert yaml_description == abstract
    assert " ".join(Path("README.md").read_text().split("\n\n")[1].split()) == abstract
    config = json.loads(Path("comparator.json").read_text())
    assert config["enable_nanoda"] is True
    transcript = Path("notes/builds/b3-comparator.command.txt").read_text()
    for message in ("nanoda kernel accepts the solution", "Lean default kernel accepts the solution",
                    "Your solution is okay!", *config["theorem_names"]):
        assert message in transcript, message
    paper_prefix = sys.argv[1] if len(sys.argv) == 2 else "b3-paper"
    assert re.fullmatch(r"[a-z0-9-]+", paper_prefix)
    receipt = json.loads(Path(f"notes/builds/{paper_prefix}-receipt.json").read_text())
    assert receipt["outside_workspace"] and not Path(receipt["build_directory"]).exists()
    assert receipt["source_sha256"] == digest("paper/paper.tex")
    assert receipt["pdf_sha256"] == digest("paper/paper.pdf")
    assert receipt["final_latex_warnings"] == []
    assert "Pages:           12" in receipt["pdfinfo"]
    changed = subprocess.check_output(["git", "diff", "--name-only", BASE, "--", ".",
                                      ":(exclude)**/.env", ":(exclude).env"], text=True).splitlines()
    changed += subprocess.check_output(["git", "ls-files", "--others", "--exclude-standard",
                                       "--exclude=.env", "--exclude=**/.env"], text=True).splitlines()
    for name in changed:
        path = Path(name)
        if path.suffix == ".md" and path.is_file():
            lines = path.read_text().splitlines()
            assert len(lines) <= 50, name
            if path.name == "README.md":
                assert all(len(line) <= 120 for line in lines), name
    audit = dict(base_revision=BASE, frozen_main=MAIN, lean_sources_unchanged=52,
                 paper_mathematics_unchanged=True, step_files=steps, exact_registry_abstract=True,
                 comparator_nanoda_enabled=True, comparator_both_kernels_accepted=True,
                 pdf_pages=12, pdf_build_outside_workspace=True, temporary_build_removed=True)
    Path("notes/records-audit-3.json").write_text(json.dumps(audit, indent=2) + "\n")
    print(json.dumps(audit, indent=2))


if __name__ == "__main__":
    main()
