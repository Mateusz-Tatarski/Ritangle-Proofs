# Verification

The entry point is [GlobalOptimality.lean](GlobalOptimality.lean). The [proof map](PROOF_MAP.md) explains which statements and calculations correspond to the paper. Use the [build instructions](README.md#build-and-verify) to reproduce the checks from source.

## Environment

- Lean 4.37.0, commit `8ace68f13a4e75a6379035dc8cb6366221ca8c1d`
- Mathlib v4.37.0, revision `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`
- Windows x86-64. The versions of transitive dependencies are pinned in [lake-manifest.json](lake-manifest.json).

## What the audit checks

[Audit.lean](tools/Audit.lean) imports the entire library. It checks that the theorem has type `GlobalClaim` without hypotheses, then checks the explicit score and density formulas for `AdmissibleFamily`. It prints the types of the main results and their dependencies. A final pass through each project module inspects every declaration with `Lean.collectAxioms` and raises an error if it finds an axiom outside the allowed three.

The approved axioms are propositional extensionality (`propext`), choice (`Classical.choice`) and the quotient principle (`Quot.sound`). A proof gap represented by `sorryAx`, or a theorem asserted as a new axiom, would fail the audit.

The [case inventory](GlobalOptimality/CertificateInventory.lean) uses the witness lists of the proof. Its equations check the endpoints, row counts, rectangle totals and split by method. The local inequalities and coverage are separate proofs. The [main theorem](GlobalOptimality/Main.lean) relies on these inequalities and coverage.

## Results

On 27 December 2026, `lake build` passed for the packed version with 20,696 jobs including dependencies. The build ran in a separate copy using the pinned dependencies and a cache from the matching source with explicit trees. Lake rebuilt the three decoder modules, all 127 case modules and their dependants. Every packed tree is checked with `decide +kernel`.

For the conversion check, Lean compared all 898 decoded trees with the corresponding explicit trees using `#eval` and structural equality. Each tree matched, including the operands and the order of the children. The two decoders also passed kernel checks for malformed input, including truncated trees, invalid tags and trailing bytes.

With one Lean worker, the largest case module, [WeightedCases.Group51](GlobalOptimality/WeightedCases/Group51.lean), took 164 seconds and reached about 14 GiB of private memory in this build.

Lake reported warnings about formatting, long declarations and unscoped options. In particular, the largest packed tree spans 238 lines in a single declaration.

The [audit output](AUDIT.txt) from `lake env lean tools/Audit.lean` matches the earlier output for every printed theorem type and axiom list. The main score, density and approximation theorems each depend only on the three listed axioms. The final audit line was

```text
Axiom check passed for 31335 declarations (24635 theorems) in 1124 project modules.
```

The count includes generated declarations and auxiliary results in the library. Project modules are those named `GlobalOptimality` or `Achievability` and their submodules. The separate audit file is a client of the library. The examples in the README also type-check.

## Source size

| Scope | Lean files | Physical lines | Lines excluding blanks and comment-only lines |
| --- | ---: | ---: | ---: |
| `GlobalOptimality` | 1,116 | 144,656 | 128,350 |
| `Achievability` | 8 | 1,714 | 1,423 |
| **Combined proof library** | **1,124** | **146,370** | **129,773** |
| Separate audit | 1 | 179 | 169 |

The counts include numerical certificates and exclude the dependencies. The subset consisting of [Main.lean](GlobalOptimality/Main.lean) and its transitive project imports contains 1,106 files and 117,366 physical lines.

The 898 tree definitions now occupy 16,662 lines, down from 147,982. Including the decoders and all auxiliary results, the proof library uses 50.4% fewer lines of code than the version with explicit trees.

## Additional kernel replay

For the packed version, `leanchecker` replayed the three decoder modules and a case module from each folder using their imported environments. Both commands exited with code zero.

```sh
lake env leanchecker --verbose GlobalOptimality.CertificateData GlobalOptimality.CellCertificates GlobalOptimality.WeightedCases.Group23 GlobalOptimality.PriceCases.Band0Part3
lake env leanchecker --verbose GlobalOptimality.InitialCertificates GlobalOptimality.InitialCases.Group15
```

The earlier version with explicit trees passed the following full replay on 27 December 2026. It completed at 19:21 UTC after 4 hours, 8 minutes and 18 seconds.

```sh
lake env leanchecker --fresh --verbose GlobalOptimality
```

This uses Lean's own kernel to replay the declarations of the imported environment from a fresh starting point. This checks the compiled declarations again with the same kernel implementation used by the build.

## Package

The archive contains all Lean source modules, the audit and its output, the Lake configuration, pinned dependency manifest and documentation. It excludes generated build products and dependency caches. The proof uses no external certificate files at build time.
