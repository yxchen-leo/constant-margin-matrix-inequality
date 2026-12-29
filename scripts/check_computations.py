"""Recompute the finite proof and supplemental examples. Python >= 3.10."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
COMPUTATIONS = ROOT / "computations"
PROOF = ["check_four", "audit_four"]
GENERATORS = ["lean_log_data", "lean_four_data"]
EXTRA = ["check_three", "check_forest", "check_recursions"]


def require(predicate, description):
    if not predicate:
        raise SystemExit("FAIL " + description)


def rerun(name):
    print("RUN", name, flush=True)
    run = subprocess.run([sys.executable, "-B", "-E", str(COMPUTATIONS / (name + ".py"))],
                         cwd=COMPUTATIONS, stdout=subprocess.PIPE, check=True)
    value = json.loads(run.stdout)
    saved = json.loads((COMPUTATIONS / "results" / (name + ".json")).read_bytes())
    require(value == saved, name + " output differs from stored JSON")
    print("PASS", name, "matched the saved data", flush=True)
    return value


def compare(proof, audit):
    first = proof["totals"]
    second = audit["totals"]
    require(first["lattice_rows"] == second["poisson_rows"] == 109, "grid")
    require(first["small_parameters"] == 396 and second["finite_rows"] == 357095, "rows")
    require(first["matrix_orbits"] == second["classes"] == 221, "orbits")
    require(first["labelled_matrices"] == second["matrices"] == 64768, "labelled matrices")
    rows = proof["exceptions"]
    require(len(rows) == len(audit["cases"]) == 6, "exception count")
    for item in rows:
        require(item["score_upper_millionths"] >= 0 and
                item["score_upper_millionths"] + item["nondivisible_upper_millionths"] < 0,
                "rounded exceptional scores")
    def data(row, fields):
        return tuple(row[key] for key in ("n", "m", "divisor", *fields))
    a = sorted(data(x, ["labelled", "orbit_count", "least_nonpermutation_value"]) for x in rows)
    b = sorted(data(x, ["matrices", "classes", "min_strict"]) for x in audit["cases"])
    require(a == b, "exceptional triples, counts and least strict values")
    print("PASS independent calculations agree on all six exceptional cases", flush=True)


def verify(proof_only=False):
    require(sys.version_info >= (3, 10) and __debug__, "use Python 3.10+ without -O")
    compare(*(rerun(name) for name in PROOF))
    for name in GENERATORS:
        print("REGENERATE", name, flush=True)
        subprocess.run([sys.executable, "-B", "-E", str(COMPUTATIONS / (name + ".py"))],
                       cwd=COMPUTATIONS, check=True)
    if not proof_only:
        for name in EXTRA:
            rerun(name)
    print("PASS finite checks and reproduction of the Lean proof data.")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--proof-only", action="store_true", help="skip supplemental examples")
    opts = cli.parse_args()
    verify(opts.proof_only)


if __name__ == "__main__":
    main()
