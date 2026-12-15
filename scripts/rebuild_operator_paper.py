#!/usr/bin/env python3
"""Compile the paper outside the workspace; retain only its PDF, rendered pages and text receipts."""
import hashlib
import json
import re
import sys
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
RECORDS = ROOT / "notes/builds"
PREFIX = sys.argv[1] if len(sys.argv) == 2 else "b3-paper"
if not re.fullmatch(r"[a-z0-9-]+", PREFIX):
    raise SystemExit("use a fresh lowercase prefix")


def run(label, command, cwd):
    transcript = RECORDS / f"{PREFIX}-{label}.txt"
    with transcript.open("x") as stream:
        result = subprocess.run(command, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT)
    print(f"{label}: exit {result.returncode}; {transcript.relative_to(ROOT)}", flush=True)
    result.check_returncode()
    return transcript.read_text()


def main():
    with tempfile.TemporaryDirectory(prefix="sp01-operator-paper-") as directory:
        scratch = Path(directory)
        run("inputs", ["rsync", "-a", "--exclude=.env", "--include=*/", "--include=*.tex",
                       "--include=*.sty", "--include=*.bib", "--exclude=*",
                       str(ROOT / "paper") + "/", str(scratch) + "/"], ROOT)
        run("engine", ["pdflatex", "--version"], scratch)
        latex = ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "-file-line-error", "paper.tex"]
        run("latex-1", latex, scratch)
        run("bibtex", ["bibtex", "paper"], scratch)
        run("latex-2", latex, scratch)
        final = run("latex-3", latex, scratch)
        for error in ("Undefined control sequence", "There were undefined references",
                      "There were undefined citations", "Rerun to get cross-references right",
                      "Overfull \\hbox", "Overfull \\vbox"):
            if error in final:
                raise RuntimeError(f"Final LaTeX pass contains: {error}")
        pdf = scratch / "paper.pdf"
        info = run("info", ["pdfinfo", str(pdf)], scratch)
        run("render", ["pdftoppm", "-scale-to", "1300", "-png", str(pdf),
                       str(RECORDS / f"{PREFIX}-page")], scratch)
        run("text", ["pdftotext", "-layout", str(pdf), str(RECORDS / f"{PREFIX}-extracted.txt")], scratch)
        run("output", ["rsync", "--exclude=.env", str(pdf), str(ROOT / "paper/paper.pdf")], ROOT)
        receipt = dict(build_directory=str(scratch), outside_workspace=True,
                       source_sha256=hashlib.sha256((ROOT / "paper/paper.tex").read_bytes()).hexdigest(),
                       pdf_sha256=hashlib.sha256(pdf.read_bytes()).hexdigest(),
                       pdfinfo=info, final_latex_warnings=[line for line in final.splitlines()
                                                        if "Warning" in line])
        (RECORDS / f"{PREFIX}-receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print("Temporary build directory and all LaTeX by-products removed.", flush=True)


if __name__ == "__main__":
    main()
