"""Check a versioned repository against its SHA-256 inventory."""
from __future__ import annotations

import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

import check_axioms
import proof_inventory

ROOT = Path(__file__).resolve().parents[1]
SUMS = "verification/SHA256SUMS"
MANIFEST = "verification/manifest.json"


def need(condition: bool, detail: str) -> None:
    if not condition:
        raise SystemExit(detail)


def verify() -> None:
    rows = (ROOT / SUMS).read_text("utf-8").splitlines()
    inventory = {}
    for line in rows:
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        need(match is not None, f"Malformed checksum entry {line!r}")
        digest, name = match.groups()
        path = ROOT / name
        need(name not in inventory and name != SUMS and name == PurePosixPath(name).as_posix()
             and ".." not in PurePosixPath(name).parts and not path.is_symlink()
             and path.resolve().is_relative_to(ROOT) and path.is_file(),
             f"Unexpected or missing file {name}")
        need(hashlib.sha256(path.read_bytes()).hexdigest() == digest, f"Changed file {name}")
        inventory[name] = digest
    need(MANIFEST in inventory, "Missing verification manifest")
    data = json.loads((ROOT / MANIFEST).read_text("utf-8"))
    need(data["sha256"] == {k: v for k, v in inventory.items() if k != MANIFEST},
         "Manifest and checksum file disagree")
    needed = {"scripts/proof_inventory.py", "lean/Independent.lean", "lean/AllMargins.lean",
              "lean/BetheMaximum.lean", "lean/DegreeLifts.lean", "computations/lean_four_data.py",
              "lean/MatrixStatement.lean", "lean/ApplyDouble.lean", "lean/ExpectedLift.lean",
              "lean/Challenge.lean", "lean/Solution.lean", "lean/lean-toolchain",
              "lean/lake-manifest.json", "lean/comparator.json", "lean/audit.json",
              "verification/lean.log", "verification/paper.log", "verification/computations.log",
              "formalization.yaml", "paper/main.tex", "output/pdf/ConstantMarginInequality.pdf", "LICENSE", "NOTICE"}
    need(needed <= set(inventory), "Incomplete release")
    for path in inventory:
        if path.endswith(".lean"):
            raw = (ROOT / path).read_bytes()
            lines = raw.decode("utf-8").splitlines()
            challenge = path == "lean/Challenge.lean"
            need(lines and lines[0] == "module" and len(lines) <= (1000 if challenge else 10000),
                 f"Missing module declaration or oversized Lean source {path}")
            if challenge:
                need(len(raw) <= 100 * 1024, "Challenge exceeds 100 KiB")
    checks = data["checks"]
    audit = json.loads((ROOT / "lean/audit.json").read_bytes())
    comparison = json.loads((ROOT / "lean/comparator.json").read_bytes())
    targets = comparison["theorem_names"]
    names = targets + audit["additional_theorems"]
    need(checks["comparison"] == targets and checks["question_placeholders"] == len(targets)
         and checks["axiom_reports"] == len(names) and checks["lean_modules"] == len(audit["modules"]),
         "The manifest and the proof scope disagree")
    modules, owners = proof_inventory.inventory(ROOT / "lean")
    question = (ROOT / "lean/Challenge.lean").read_text("utf-8")
    expected_names = proof_inventory.theorem_names(question)
    need(modules == audit["modules"] and len(owners) == len(names)
         and set(owners) == set(names) and set(expected_names) == set(targets)
         and len(expected_names) == len(targets) == question.count(":= by sorry"),
         "The theorem declarations or the independent import graph changed")
    doc = (ROOT / "docs/theorem-map.md").read_text("utf-8")
    rows = re.findall(r"(?m)^\| (\d+) \| \[\x60([^\x60]+)\x60\]\(\.\./lean/Challenge\.lean#L(\d+)-L(\d+)\)"
                      r" \| [^|]+ \| \[\w+\]\(\.\./lean/(\w+)\.lean#L(\d+)\) \|$", doc)
    need([name for _, name, *_ in rows] == targets, "Statement index out of sync")
    question_lines = question.splitlines()
    proof_lines = {}
    for i, (number, name, start, end, module, line) in enumerate(rows, 1):
        if module not in proof_lines:
            proof_lines[module] = (ROOT / f"lean/{module}.lean").read_text("utf-8").splitlines()
        short = name.rsplit(".", 1)[-1]
        need(int(number) == i and module == owners[name]
             and 1 <= int(start) <= int(end) <= len(question_lines)
             and question_lines[int(start)-1].startswith(f"theorem {short} ")
             and question_lines[int(end)-1].endswith(":= by sorry")
             and 1 <= int(line) <= len(proof_lines[module])
             and re.search(rf"\b{re.escape(short)}\b", proof_lines[module][int(line)-1]),
             f"Broken source reference for {name}")
    log = (ROOT / "verification/lean.log").read_text("utf-8")
    axiom_rows = re.findall(r"(?m)^AXIOMS (\S+) \[([^\]]*)\]$", log)
    need([name for name, _ in axiom_rows] == names and
         all(set(filter(None, row.split(", "))) <= check_axioms.STANDARD for _, row in axiom_rows)
         and set(comparison["permitted_axioms"]) == check_axioms.STANDARD,
         "Unexpected axiom in the recorded audit")
    need(sorted(re.findall(r"(?m)^BUILD (\S+)$", log)) ==
         sorted(row["module"] for row in audit["modules"]) and
         "Lean default kernel accepts the solution" in log and
         f"Lake.Check matched {len(targets)} statements and checked {len(names)} theorem dependencies." in log,
         "The recorded comparison, audit or kernel replay does not cover this revision")
    if (ROOT / ".git").exists():
        result = subprocess.run(["git", "ls-files", "-z"], cwd=ROOT, capture_output=True,
                                check=True)
        tracked = set(result.stdout.decode("utf-8").strip("\0").split("\0"))
        need(tracked == set(inventory) | {SUMS},
             f"Difference from Git file set {sorted(tracked ^ (set(inventory) | {SUMS}))}")
    print(f"PASS {len(inventory)} SHA-256 entries and manifest")


if __name__ == "__main__":
    verify()
