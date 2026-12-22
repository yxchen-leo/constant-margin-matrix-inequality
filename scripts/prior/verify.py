"""Check the rational formulation against a pinned, external coefficient theorem.

The 4.33.1 reproduction is independent of the self-contained project in lean/.
The source files under lean/ are reused after three compatibility renamings.
The upstream proofs remain in their original project. See docs/lean-bridge.md.
Use a trusted installation of the pinned Lean toolchain and Mathlib packages.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
BASE = "37c405046eea9610d5f3db76b0e7e86f9cfcc26833ff70d35365f7b980ce73dd"
MANIFEST = "3aef78c69673745040887cb5334c1036f2ae8c753d693bc982e5c8dc90fb24ef"
ORDER = ["HKVBridge", "HKVAnswer"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def checked(path, expected):
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == expected, "Source hash mismatch at " + str(path))
    return data


def prepare(external, statement, project):
    meta = json.loads(checked(HERE / "sources.json", BASE))
    expected = json.loads(checked(external / "lake-manifest.json", MANIFEST))
    available = json.loads((project / "lake-manifest.json").read_bytes())
    deps = {p["name"]: p["rev"] for p in available["packages"]}
    libs = []
    for p in expected["packages"]:
        name = p["name"]
        require(deps.get(name) == p["rev"], "Wrong revision in manifest for " + name)
        checkout = project / ".lake" / "packages" / name
        if (checkout / ".git").exists():
            revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout)
            require(revision.decode().strip() == p["rev"], "Wrong checkout for " + name)
            require(not subprocess.check_output(["git", "status", "--porcelain", "-uno"], cwd=checkout),
                    "Modified tracked dependency " + name)
        path = checkout / ".lake" / "build" / "lib" / "lean"
        if name != "Cli" or path.is_dir():
            require(path.is_dir(), "Compile the dependency at " + str(path))
            libs.append(path)
    require(deps["mathlib"] == meta["mathlib"], "Wrong Mathlib")
    sources = {}
    for mod, check in meta["modules"].items():
        require(re.fullmatch(r"HKV28(?:\.\w+)?", mod), "Unexpected name " + mod)
        data = checked(external / location(mod), check)
        for line in data.decode().splitlines():
            if line.startswith("import "):
                dep = line.split()[1]
                require(dep in sources or dep.startswith("Mathlib."), "Dependency order at " + mod)
        sources[mod] = data
    require(len(sources) == 46 and list(sources)[-1] == "HKV28", "Unexpected module list")
    raw = checked(statement, meta["statement"]["sha256"])
    blob = b"blob " + str(len(raw)).encode() + b"\0" + raw
    require(hashlib.sha1(blob).hexdigest() == meta["statement"]["blob"], "Incorrect statement")
    # Retain the declaration's proposition literally, including the signed power.
    prop = raw.replace(b"theorem main : ", b"def Target : Prop := ", 1)
    prop = prop.replace(b" := by\n  sorry\n", b"\n", 1)
    require(b"sorry" not in prop and hashlib.sha256(prop).hexdigest() == meta["target"],
            "Failed to isolate the registered type")
    sources["MatrixStatement"] = prop
    local = meta["translations"]
    require(set(local) == {m + ".lean" for m in ORDER}, "Local module list")
    for mod in ORDER:
        data = checked(HERE / location(mod), local[mod + ".lean"])
        require(not re.search(rb"\b(axiom|sorry|admit|native_decide|unsafe)\b", data), "Proof gap")
        sources[mod] = data
    # The input and the generated source for the older compiler are both pinned.
    # Only the names of the mathlib lemmas differ.
    for mod, pins in meta["extensions"].items():
        require(re.fullmatch("[A-Za-z0-9]+", mod) and mod not in sources, "Bad extension")
        base = HERE if mod in meta["exports"] else HERE.parents[1] / "lean"
        code = checked(base / location(mod), pins["source"]).decode("utf8")
        code = (code.replace("ite_eq_left", "if_pos").replace("ite_eq_right", "if_neg")
                    .replace("prod_le_prod₀", "prod_le_prod"))
        data = code.encode("utf8")
        require(hashlib.sha256(data).hexdigest() == pins["legacy"], "Bad adaptation in " + mod)
        require(not re.search(r"\b(axiom|sorry|admit|native_decide|unsafe)\b", code), "Proof gap")
        sources[mod] = data
    return sources, libs, meta


def location(name):
    return Path(name.replace(".", "/") + ".lean")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hkv", type=Path, required=True)
    parser.add_argument("--statement", type=Path, required=True)
    parser.add_argument("--project", type=Path, help="Project with matching .lake/packages. Defaults to --hkv.")
    parser.add_argument("--bin", type=Path, required=True, help="Lean installation's bin directory")
    parser.add_argument("--build", type=Path, required=True, help="A new scratch directory")
    parser.add_argument("--audit-only", action="store_true", help="Check input files and paths, without building")
    a = parser.parse_args()
    src = a.hkv.resolve()
    sources, libs, meta = prepare(src, a.statement.resolve(), (a.project or src).resolve())
    suffix = ".exe" if os.name == "nt" else ""
    lean = a.bin.resolve() / ("lean" + suffix)
    checker = a.bin.resolve() / ("leanchecker" + suffix)
    require(lean.is_file() and checker.is_file(), "Check --bin")
    print("Verified hashes of the prior sources, statement, and local proof files.", flush=True)
    if a.audit_only:
        return
    out = a.build.resolve()
    require(not out.is_relative_to(HERE), "Use scratch space outside the translation sources")
    out.mkdir(exist_ok=False, parents=True)
    cache, logs, inp = out / "lib", out / "logs", out / "src"
    for p in (cache, logs, inp):
        p.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [cache] + libs)),
               LEAN_NUM_THREADS="1", LEAN_SYSROOT=str(lean.parent.parent), MIMALLOC_PURGE_DELAY="0",
               PATH=str(lean.parent) + os.pathsep + os.environ.get("PATH", ""))
    report = {"upstream": meta["commit"], "mathlib": meta["mathlib"],
              "statement": meta["statement"]["blob"], "steps": {}}

    def run(name, args):
        start = time.monotonic()
        log = logs / (name + ".log")
        with log.open("wb") as file:
            code = subprocess.run(args, cwd=out, env=env, stdout=file, stderr=subprocess.STDOUT).returncode
        data = log.read_bytes()
        duration = round(time.monotonic() - start, 2)
        print(name, code, duration, flush=True)
        report["steps"][name] = {"exit": code, "seconds": duration,
                                  "output": hashlib.sha256(data).hexdigest()}
        require(code == 0, "See " + str(log))
        return data.decode("utf8").strip()

    version = run("version", [lean, "--version"])
    require("version 4.33.1," in version and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in version,
            "Unexpected Lean version")
    report["version"] = version
    for mod, data in sources.items():
        source = inp / location(mod)
        target = (cache / location(mod)).with_suffix(".olean")
        source.parent.mkdir(exist_ok=True, parents=True)
        target.parent.mkdir(exist_ok=True, parents=True)
        source.write_bytes(data)
        text = run(mod, [lean, "-j1", "-DElab.async=false", "-R", inp, "-o", target, source])
        require("sorryAx" not in text and "uses 'sorry'" not in text, "Unverified dependency")
        report["steps"][mod]["source"] = hashlib.sha256(data).hexdigest()
        if mod in ORDER:
            name = "verified_MO198423" if mod == "HKVAnswer" else "TableTranslation.of_coeff"
            expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            require(text == expected, "The axiom report differs. Check " + mod + ".log")
            report.setdefault("axioms", []).append(expected)
        if mod in meta["exports"]:
            expected = [f"'{t}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                        for t in meta["exports"][mod]]
            require(text.splitlines() == expected, "Unexpected axiom report in " + mod)
            report.setdefault("axioms", []).extend(expected)
    require(len(report["axioms"]) == 11, "Incomplete axiom audit")
    text = run("kernel", [checker, "-v", "--fresh", "ExpectedLift"])
    require("replaying ExpectedLift with --fresh" in text, "Check the kernel output")
    (out / "report.json").write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf8")
    print("Replayed ExpectedLift and its imports with --fresh.", flush=True)


if __name__ == "__main__":
    main()
