"""Reproduce one manuscript, ancillary archive, finite tests and Lean checks."""
import argparse
from hashlib import sha256
import json

import build_paper
import check_computations
import check_lean
import package_arxiv
import verify_release


def archive(opts: argparse.Namespace, test: bool) -> None:
    path = package_arxiv.DEFAULT
    package_arxiv.package(path, test, opts.engine, opts.cached)
    if not opts.worktree:
        manifest = build_paper.ROOT / "verification" / "manifest.json"
        expected = json.loads(manifest.read_bytes())["archive"]
        if path.name != expected["name"] or sha256(path.read_bytes()).hexdigest() != expected["sha256"]:
            raise SystemExit("Rebuilt source ZIP differs from the release inventory")
        print("PASS release source ZIP checksum")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    build_paper.arguments(parser)
    check_lean.arguments(parser)
    parser.add_argument("--paper-only", action="store_true",
                        help="Build the paper, check finite examples and test the ZIP")
    parser.add_argument("--worktree", action="store_true",
                        help="Check edited sources without enforcing the release hashes")
    parser.add_argument("--quick", action="store_true",
                        help="Verify the inventory, recreate the source archive and run all five computations")
    parser.add_argument("--proof-only", action="store_true",
                        help="Run the two order-four computations and reproduce the Lean data")
    opts = parser.parse_args()
    if opts.proof_only:
        if opts.quick or opts.paper_only or opts.lake_comparator:
            parser.error("--proof-only is a separate computation check")
        check_computations.verify(proof_only=True)
        return
    if opts.quick:
        if opts.worktree or opts.paper_only or opts.lake_comparator:
            parser.error("--quick requires a release checkout and does not run compilers")
        verify_release.verify()
        check_computations.verify()
        archive(opts, False)
        print("PASS quick checks. Lean and TeX compilers were not run.")
        return
    if opts.paper_only and opts.lake_comparator:
        parser.error("The Linux comparator requires the Lean checks")
    if not opts.worktree:
        verify_release.verify()
    root = build_paper.ROOT
    build_paper.build(root / "paper", root / "build" / build_paper.PDF,
                      opts.engine, opts.cached)
    check_computations.verify()
    archive(opts, True)
    if not opts.paper_only:
        check_lean.verify(opts)
    print("PASS manuscript and computations" if opts.paper_only else "PASS all checks")


if __name__ == "__main__":
    main()
