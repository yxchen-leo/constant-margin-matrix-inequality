"""Recover the import graph and named public theorem declarations of this project.

The source convention is one unindented public declaration per theorem, optionally
with a simple attribute, and explicit namespace ends. Lean resolves every name in
Audit.lean. The separate checker compares types and replays proof dependencies.
"""
from __future__ import annotations

import re
from pathlib import Path

HEADER = re.compile(r"^(?:public )?import (\S+)$", re.M)
DECL = re.compile(r"^(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+([\w.']+)(?=\s|$)")


def theorem_names(text: str) -> list[str]:
    prefix = []
    names = []
    for line in text.splitlines():
        if line.startswith("namespace "):
            prefix.append(line.split()[1])
        elif line.startswith("end "):
            if not prefix or prefix.pop() != line.split()[1]:
                raise ValueError(f"Unexpected namespace end {line}")
        elif match := DECL.match(line):
            names.append(".".join([*prefix, match[1]]))
    if prefix:
        raise ValueError(f"Unclosed namespace {prefix}")
    return names


def inventory(root: Path) -> tuple[list[dict], dict[str, str]]:
    files = {f.stem: f for f in root.glob("*.lean")}
    owners = {}
    modules = []
    visiting, seen = set(), set()

    def visit(name: str) -> set[str]:
        if name in visiting or name not in files:
            raise ValueError(f"Missing or cyclic local import {name}")
        if name in seen:
            return closure[name]
        visiting.add(name)
        text = files[name].read_text(encoding="utf-8")
        imports = HEADER.findall(text)
        deps = {name}
        for dep in imports:
            if not dep.startswith("Mathlib."):
                deps.update(visit(dep))
        visiting.remove(name)
        if name != "Challenge" and "Challenge" in deps:
            raise ValueError(f"A proof depends on the statement module through {name}")
        if name not in ("Challenge", "Audit"):
            for theorem in theorem_names(text):
                if theorem in owners:
                    raise ValueError(f"Duplicate declaration {theorem}")
                owners[theorem] = name
        seen.add(name)
        modules.append({"module": name, "imports": imports})
        closure[name] = deps
        return deps

    closure = {}
    visit("Challenge")
    visit("Solution")
    visit("Audit")
    if seen != set(files) or closure["Solution"] != seen - {"Challenge", "Audit"}:
        raise ValueError(f"Unexpected module layout {sorted(set(files) - seen)}")
    for name in ("Independent", "Dilations", "DegreeLifts", "DoubledCycle",
                 "TableCounts", "GridPrecision", "ScoreWitness", "TiltTranspose",
                 "CrossEquality"):
        if "Channel" in closure[name] or "AllMargins" in closure[name]:
            raise ValueError(f"Unexpected general comparison dependency in {name}")
    if "AllMargins" not in closure["ApplyDouble"]:
        raise ValueError("Missing local all-order proof")
    return modules, owners
