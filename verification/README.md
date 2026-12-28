# Verification record

Local candidate 1.3.0-rc1 · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [Reproduction](../docs/reproduction.md)

| Check | Result |
| --- | --- |
| [Clean Lean 4.35.0 build](lean.log) | 45 local modules and 46 prepared upstream modules. Pinned Mathlib and dependencies used cached objects. |
| Axioms | 248 declarations. 242 use all three permitted axioms, four use only `propext` and two use `propext` and `Quot.sound`. The third permitted axiom is `Classical.choice`. |
| Independent comparison | `Lake.Check` matched 42 statements and the referenced definitions. The last three targets no longer require a doubled-order comparison. |
| Kernel replay | `leanchecker --from-export` accepted all audited declarations and their dependencies in a fresh kernel. |
| [Finite checks](computations.log) | Five programs matched the stored data, including the two independent order-four implementations. |
| [Paper and archive](paper.log) | Tectonic rebuilt the manuscript from source and after extraction. All 22 pages meet the one-inch margin check including headers and footers. |

The Windows checks used Lean's public Lake libraries. The optional Linux Lake CLI comparison requires bubblewrap and user namespaces. `Challenge.lean` has 42 deliberate placeholders in an isolated environment. The proof graph contains none. See the [theorem map](../docs/theorem-map.md) for the exact coverage.

## Provenance and scope

The [unified build](../docs/lean-bridge.md) reproduces the coefficient theorem of yukiiqwq245 and applies it to the switch. The bound in doubled order is an intermediate theorem. The separate [4.33.1 record](prior.json) is historical. Its 80 modules and 11 axiom reports are not added to the current counts.

The independent stability route remains partially formalized. The real grid inequality is proved directly in Lean. The score estimates and enumeration of the exceptional matrices are checked by Python. Identifying the root limit with the variational Bethe permanent uses cited results.

## Source integrity

Run `python -B scripts/verify_release.py` to verify the repository inventory. The checksums cover the manifest and exclude the checksum file itself. [The adapter](../scripts/prepare_hkv.py) verifies both the 46 external inputs and their derived sources. Neither set of upstream files is distributed here. The combined archive contains 93 entries, with its digest recorded in [manifest.json](manifest.json). The 4.35.0 project was rebuilt from a fresh extraction with the upstream inputs supplied separately. These checks establish reproducibility within the stated environment. They do not establish novelty or peer review.
