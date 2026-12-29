# Verification record

[Version 1.3.0](https://github.com/yxchen-leo/constant-margin-matrix-inequality/releases/tag/v1.3.0) · [Manifest](manifest.json) · [SHA-256 inventory](SHA256SUMS) · [Reproduction](../docs/reproduction.md)

| Check | Result |
| --- | --- |
| [Clean Lean 4.35.0 builds](lean.log) | 130 fresh modules in the repository and again from the ancillary archive. The solution imports 127 proof and definition modules. The two other modules are Challenge and Audit. The pinned Mathlib and its dependencies used cached objects. |
| Axioms | All 1,162 named public theorems were audited. 1,098 use all three permitted axioms. 36 use just `propext` and `Quot.sound`, 23 only `propext`, four only `Quot.sound` and one uses none. The third permitted axiom is `Classical.choice`. |
| Independent statements | `Lake.Check` matched 100 compiled statements and their referenced definitions. The only 100 expected placeholder warnings come from [Challenge](../lean/Challenge.lean). No solution module imports it. |
| Kernel replay | `leanchecker --from-export` accepted the exported theorems and their dependencies in an empty kernel environment. |
| [Finite checks](computations.log) | All five Python programs matched their stored results. The two proof data programs also reproduced the logarithm checks, slopes, orbit transitions, witnesses and counts. |
| [Paper and archive](paper.log) | Tectonic rebuilt a 28-page manuscript from source and again after extraction. All pages meet the one-inch margin requirement, including headers and page numbers. |

## Proof boundaries

The [theorem map](../docs/theorem-map.md) lists the 100 statements, identifies the implications that take hypotheses and links to every supporting theorem. The independent stability argument proves the two ranges of Theorem 1.1, with the finite reductions and the two numerical tables checked in Lean. The direct estimates identify the variational limit. The proof of Theorem 9.3 applies in arbitrary order under its support condition.

For Theorem 1.3, the [local implementation](../docs/lean-bridge.md) of the earlier argument by yukiiqwq245 supplies the weak comparison in doubled order. Items 40–42 have no such premise. Item 79 is expressly a conditional statement about dilation, and item 92 rules out the stronger grouped comparison. The original rational statement (item 100) needs neither a range condition nor a doubling hypothesis.

For a compatibility check we compiled all 42 statements in the [previous statement file](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/6a58768fbc252ddffb586aa6577546fbf7d10d24/lean/Challenge.lean) and compared them with the current solution. `Lake.Check` accepted all 42, including the three older implications. The 100 statements above count the strengthened versions at positions 40–42 only.

## Testing the separation of the proofs

To build the branches for Sections 2–9 and their finite computations on their own, start in `lean/` with the pinned dependency cache and run

```sh
lake build +Independent +Dilations +DegreeLifts +DoubledCycle +TableCounts +GridPrecision +ScoreWitness +TiltTranspose +TiltNumerical
```

For an additional test we copied only the 95 local modules reachable from those nine roots into an empty directory. The sources for Appendix A, the unrestricted comparison, its applications and Challenge were absent. We built the 95 modules, imported the nine roots in a temporary aggregate, checked the axioms of all 892 named theorems in this set and replayed their export. These include 89 of the 100 compared statements. This count includes conditional lemmas such as item 79. The comparison of the 100 statement types was performed separately on the complete project.

## Testing the original question

We applied `verified_MO198423` directly to the [catalogue statement](https://github.com/lefttosolve2/open-math-agents/blob/7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6/statements/mo-198423.lean) in a fresh namespace. All original quantifiers and the signed exponent were retained. For a negative control we changed only $2k-k^2$ to $3k-k^2$ inside the definition of `Target` in a disposable copy of Challenge. The theorem name and its reference to `Target` stayed the same. `Lake.Check` accepted the original export and rejected the modified definition. We also tested 15 changes to temporary source copies, including missing module headers, a dependency on Challenge, an import of the general comparison into the independent proof, an omitted theorem and an extra axiom. The source checks rejected every change.

## Manuscript checks

The release build used the following commands with a populated Tectonic cache, from the repository root.

```sh
python -B scripts/build_paper.py --engine tectonic --cached --out output/pdf/ConstantMarginInequality.pdf
python -B scripts/check_pdf.py
python -B scripts/verify_all.py --worktree --paper-only --engine tectonic --cached
```

The final TeX log contained no compilation errors, missing glyphs, unresolved citations or references, multiply defined labels, rerun requests, overfull or underfull boxes. Page images were inspected, including the cycle figure, both tables and the appendix. The measured margins include all visible ink. A separate PDF inspection found 22 embedded fonts, 133 named destinations and 198 working internal links. The 12 external links match the URLs in the reference source. The two local rebuilds and the distributed PDF had identical bytes. A different TeX installation can change the output.

## Source integrity

`python -B scripts/verify_all.py --quick` verifies the repository inventory, reruns the finite checks and compares a newly created archive with its recorded hash. The inventory covers the manifest and excludes the checksum file itself. The 177-entry source ZIP is distributed as `paper-source.zip`. It includes the 130 Lean modules, the separate type checker and the complete TeX sources. The archived source tree uses the same proof files and dependency pins as the repository.

The local checks used Windows and the pinned Lean distribution's Lake libraries. The optional Linux `lake comparator` invocation is a separate check that requires bubblewrap and user namespaces. All counts refer to this version alone. The [historical 4.33.1 report](https://github.com/yxchen-leo/constant-margin-matrix-inequality/blob/v1.2.0/verification/prior.json) documents an earlier application. Verification establishes the listed facts about the formal statements and files. Novelty, external review and public registration are separate questions.
