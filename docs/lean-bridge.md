# From the earlier coefficient theorem to MathOverflow 198423

The [original problem](https://mathoverflow.net/questions/198423) and [catalogue statement by @caprest](https://github.com/lefttosolve2/open-math-agents/blob/7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6/statements/mo-198423.lean) ask for the same inequality. This page describes how to check the answer for every order. The [theorem map](theorem-map.md) records the 4.35.0 declarations and their scope.

## What is being compared

* The order k is positive. The integers M and N satisfy 0 < M < N, so N is positive. Both row and column sums of the nonnegative integer matrix B equal N.
* The sum is over nonnegative integer matrices A of margin M with A bounded entry by entry by B. Every entry is at most M. Thus `Fin (M+1)` includes the endpoint and encodes each admissible matrix exactly once. See `Margin.unique_matrix` and `Margin.legal_iff` in [MatrixBridge.lean](../lean/MatrixBridge.lean).
* The other entries of the row have sum M minus the chosen entry of A. Their sum in B is N minus the corresponding entry. This proves the bound between the two indices in the lower binomial coefficient, hence strict positivity of the denominator. A zero entry of B contributes the factor $1/\binom NM$ before normalization.
* The exponent $2k-k^2$ is an integer. It is 1 at order one, 0 at order two and negative at every larger order. In order one the single term is $\binom NM$. For the all-ones matrix of order two with M = 1 and N = 2 the two admissible terms each have weight 1. The comparison is strict in that example.

## Implication in all orders

The [earlier formalization by yukiiqwq245](https://github.com/yukiiqwq245/Math/tree/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28) proves [HKV.coefficientwise](https://github.com/yukiiqwq245/Math/blob/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28/HKV28/Conjecture28.lean#L17-L20) for splits into two margins. For a table B it bounds its factorial coefficient by the sum of the products of coefficients for all pairs of tables adding to B. This is an inequality for each exponent matrix. A comparison of numerical evaluations alone would not give the required implication.

[HKVBridge.lean](../lean/HKVBridge.lean) bijects the split tables with the admissible A. The second table is B minus A. Dividing by the positive coefficient of B and multiplying by the signed power of the binomial coefficient gives precisely the unnormalized sum. The lemma `TableTranslation.identity` computes this equality in the reals. Then `TableTranslation.of_coeff` uses order reflection for the rational embedding to recover the rational conclusion.

[HKVAnswer.lean](../lean/HKVAnswer.lean) applies this implication to the earlier result. The conclusion `verified_MO198423` has all the original quantifiers. [MatrixStatement](../lean/MatrixStatement.lean) keeps the catalogue definitions and proposition. It uses module syntax and replaces the placeholder declaration by `OMA.S_mo_198423.Target`. There is no order cutoff and no assertion about equality in this proposition.

## What the switch adds

Theorem 1.3 concerns any order and any margins in the question. If a cell has value strictly between zero and N, the set of splits realizes at least two different counts there. Switching this cell between two copies removes exactly the ordered pairs of splits with different counts. The two omitted pairs in opposite orders already give the loss in (10.2).

* [CrossLoss](../lean/CrossLoss.lean) and [CrossDouble](../lean/CrossDouble.lean) establish the estimates without the prior result. [CrossEquality](../lean/CrossEquality.lean) uses a non-strict doubled-order hypothesis. These files belong to the 4.35.0 project.
* [ApplyDouble](../lean/ApplyDouble.lean) supplies that hypothesis with `verified_MO198423` at order $2k$. In the namespace `Margin.Cross`, see `gap_all_orders`, `rational_all_orders`, `quantitative_all_orders`, `coefficients_all_orders`, `evaluations_all_orders` and `root_limit_all_orders`. In particular the gap holds without a support restriction.
* [ExpectedLift](../lean/ExpectedLift.lean) uses the earlier expansion of the expected permanent. The checks of `coefficient_matches`, `expectation`, `expectation_equality` and `permutation_lift_limit` refer to the actual expectation for permutation lifts. The root limit is the infimum of every positive tail. The identification with the variational Bethe permanent uses the literature in Section 8 of the paper.

## Unified build with Lean 4.35.0

The dependency is [yukiiqwq245/Math at da72eb59](https://github.com/yukiiqwq245/Math/tree/da72eb5945121186f9d72424a25da563e4517c8f/Conjecture28). The repository and manuscript archive do not include its source code. Download the pinned ZIP once or supply a local checkout of the same revision. Start at the project root, or in `anc/` for the combined source archive.

```sh
curl -fLsS https://github.com/yukiiqwq245/Math/archive/da72eb5945121186f9d72424a25da563e4517c8f.zip -o Math.zip
python -B scripts/prepare_hkv.py Math.zip
(cd lean && lake exe cache get && lake build)
python -B scripts/check_lean.py --jobs 2
```

With an existing Mathlib cache, `python -B scripts/check_lean.py --hkv /path/to/Conjecture28 --mathlib /path/to/mathlib` suffices. This path does not need the older compiler or a separate copy of the question. The [preparer](../scripts/prepare_hkv.py) verifies all 46 source hashes against [the original inventory](../scripts/prior/sources.json). It adds module and export syntax, updates import paths and renamed lemmas, and removes unused implicit typeclass parameters from selected helper declarations. It checks all derived hashes in [ported.json](../scripts/prior/ported.json) before writing ignored files under `lean/HKV28/` and `lean/HKV28.lean`. It refuses to overwrite a modified copy. The checker also verifies the isolated catalogue proposition against the original target hash after stripping the module syntax.

The old conditional implications remain in `Margin.Cross`. The 42-target comparison now ends with `gap_all_orders`, `rational_all_orders` and `evaluations_all_orders`. They require only the original data, margin and support conditions. The zero-dimensional extension uses the unique empty permutation. At positive order `doubled_checked` supplies the weak bound from `verified_MO198423`. The exported proof therefore includes the earlier theorem and its proof dependencies. Standard axioms are checked again on the export.

## Historical reproduction with Lean 4.33.1

Use Python 3.10 or later, Git, elan, a trusted Lean toolchain and a matching compiled Mathlib cache. The following POSIX shell example starts in this repository. It downloads two pinned public inputs into a new temporary directory. Inspect the external sources before building. For a machine without network access, prepare these inputs and the dependencies in advance.

```sh
set -eu
tmp=$(mktemp -d)
git -c core.autocrlf=false clone --no-checkout --filter=blob:none https://github.com/yukiiqwq245/Math.git "$tmp/Math"
git -C "$tmp/Math" -c core.autocrlf=false checkout --detach da72eb5945121186f9d72424a25da563e4517c8f
hkv="$tmp/Math/Conjecture28"
curl -fLsS https://raw.githubusercontent.com/lefttosolve2/open-math-agents/7a565c6b4cad04e0ae5bdeca9ca0a252ec228be6/statements/mo-198423.lean -o "$tmp/mo-198423.lean"
(cd "$hkv" && lake exe cache get)
prefix=$(cd "$hkv" && lean --print-prefix)
python -B scripts/prior/verify.py --hkv "$hkv" \
  --statement "$tmp/mo-198423.lean" --bin "$prefix/bin" --build "$tmp/check"
```

The [input inventory](../scripts/prior/sources.json) pins the 46 external sources, Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`, the original statement and its derived type, the local proofs and the hashes of their compiler-specific versions. Use LF line endings. The script checks the manifest, revisions of Git checkouts and input hashes. The compiler and compiled dependencies must come from trusted installations. They are separate from the release.

For a project with the same dependencies already built, add `--project PATH`. This selects that project's Lake manifest and package directory. An optional `--audit-only` checks the inputs and executable paths without building. Use a fresh directory for each full rerun.

The driver compiles 80 modules. There are 46 upstream modules, the extracted statement, two translation files, 29 files from the local Lean project and two applications. When compiling the shared files it substitutes the older API names for `ite_eq_left`, `ite_eq_right` and `prod_le_prod₀`. Both input and output hashes are checked. The driver checks 11 axiom reports and runs `leanchecker -v --fresh ExpectedLift`. The report goes to `report.json` under the chosen build directory. See the [release record](../verification/prior.json).

The 4.33.1 application and translation files use the older import convention. These legacy files remain outside the main comparison. The historical driver still takes the external development and the original catalogue file as two separate inputs.
