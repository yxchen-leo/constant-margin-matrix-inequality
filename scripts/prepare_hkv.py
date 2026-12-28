"""Prepare the upstream Lean sources locally, without redistributing them."""
from __future__ import annotations

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import zipfile

HERE = Path(__file__).resolve().parent
LEAN = HERE.parent / "lean"
LOCK = HERE / "prior" / "ported.json"
INPUT = HERE / "prior" / "sources.json"
PIN = "37c405046eea9610d5f3db76b0e7e86f9cfcc26833ff70d35365f7b980ce73dd"


def require(test, msg):
    if not test:
        raise SystemExit(msg)


def sources():
    raw = INPUT.read_bytes()
    require(sha256(raw).hexdigest() == PIN, "Unexpected source manifest")
    return json.loads(raw)


def adapt(name: str, code: str) -> bytes:
    """Only change module/export syntax, moved imports and renamed lemmas, and omit unused typeclasses."""
    code = code.replace("Mathlib.Data.Real.Basic", "Mathlib.Basic.Real.Basic")
    if name == "HKV28.Lifts":
        code = code.replace("import HKV28.Counts", "import HKV28.Counts\n"
                            "import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset")
    if name == "HKV28.Conditional":
        for n in ("v_match", "one_cancel", "pay_cancel"):
            code = code.replace("lemma " + n, "omit [DecidableEq E] [DecidableEq S] in\nlemma " + n)
        code = code.replace("prod_le_one ", "prod_le_one₀ ")
    if name == "HKV28.Surgery":
        for n in ("decode", "swap_inj"):
            code = code.replace("lemma " + n, "omit [Fintype E] [Fintype A] in\nlemma " + n)
    if name == "HKV28.Frequencies":
        for n in ("freq_x", "freq_y", "marginals", "pe_sum"):
            code = code.replace("lemma " + n, "omit [DecidableEq S] [DecidableEq E] in\nlemma " + n)
        code = code.replace("lemma typed_size ", "omit [DecidableEq E] in\nlemma typed_size ")
        code = code.replace("lemma hist_typed ", "omit [DecidableEq S] [DecidableEq E] in\nlemma hist_typed ")
    if name == "HKV28.Endpoints":
        for lemma, args in [
            ("port_nn", "[Fintype E] [Fintype A] [Fintype S] [DecidableEq E] [DecidableEq S]"),
            ("summand_one", "[Fintype A] [DecidableEq E] [DecidableEq S]"),
            ("Zt_one", "[DecidableEq E]"),
            ("press_lower", "[DecidableEq E]"),
            ("hard_sum", "[DecidableEq E]"),
            ("press_zero", "[DecidableEq E]"),
            ("Zt_lower", "[DecidableEq E]"),
            ("Zt_zero", "[DecidableEq E]"),
        ]:
            code = re.sub(rf"(?m)^((?:lemma|theorem) {lemma} )", rf"omit {args} in\n\1", code)
    renames = {"if_pos": "ite_eq_left", "if_neg": "ite_eq_right",
               "if_true": "ite_true", "if_false": "ite_false",
               "dif_pos": "dite_eq_left", "dif_neg": "dite_eq_right",
               "prod_le_prod": "prod_le_prod₀", "prod_le_prod'": "prod_le_prod"}
    code = re.sub(r"\b(?:if_pos|if_neg|if_true|if_false|dif_pos|dif_neg|prod_le_prod'?)(?![\w'])",
                  lambda m: renames[m[0]], code)
    body = re.sub("(?m)^import ", "public import ", code)
    end = list(re.finditer("(?m)^public import .+$", body))[-1].end()
    return ("module\n\n" + body[:end] + "\n\n@[expose] public section" + body[end:]).rstrip().encode() + b"\n"


def names():
    return {mod: mod.replace(".", "/") + ".lean" for mod in sources()["modules"]}


def check():
    pins = json.loads(LOCK.read_bytes())
    require(set(pins) == set(names().values()), "Unexpected port inventory")
    for rel, digest in pins.items():
        path = LEAN / rel
        require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(LEAN)
                and sha256(path.read_bytes()).hexdigest() == digest,
                f"Missing or changed {rel}. Run python scripts/prepare_hkv.py SOURCE first.")
    return pins


def prepare(src: Path):
    upstream = sources()
    if src.is_dir():
        inputs = {m: (src / rel).read_bytes() for m, rel in names().items()}
    else:
        prefix = "Math-" + upstream["commit"] + "/Conjecture28/"
        with zipfile.ZipFile(src) as archive:
            inputs = {m: archive.read(prefix + rel) for m, rel in names().items()}
    files = {}
    for name, data in inputs.items():
        require(sha256(data).hexdigest() == upstream["modules"][name], "Wrong source " + name)
        files[names()[name]] = adapt(name, data.decode())
    require({rel: sha256(raw).hexdigest() for rel, raw in files.items()}
            == json.loads(LOCK.read_bytes()), "Adaptation differs from the pinned Lean 4.35.0 sources")
    for rel, raw in files.items():
        path = LEAN / rel
        require(path.resolve().is_relative_to(LEAN) and not path.is_symlink()
                and (not path.exists() or path.read_bytes() == raw),
                f"Refusing to overwrite modified {path}")
    for rel, raw in files.items():
        path = LEAN / rel
        if not path.exists():
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(raw)
    check()
    print(f"Verified and prepared {len(files)} modules from {upstream['upstream']} at {upstream['commit']}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path, help="Pinned GitHub ZIP or its Conjecture28 directory")
    prepare(parser.parse_args().source)
