# Verification record

[The theorem](../GMP.lean#L70) and [its independent restatement](../scripts/Statement.lean) were checked on Linux x86-64 with Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`.

## Source identity

The [current manifest](../sources.sha256) covers 3,457 proof and verification inputs. Its SHA-256 digest is `d889f18e11f558d3dadc6967572140f8e185d622cd0a03f52495e20ebe9b5d4a`. Run `bash replay.sh --check-files` from the graphic-matroid-parity directory.

The logs below refer to the [original manifest](https://github.com/tomabou/math/blob/a9c74f3ff31b340994f0bbb70b8bc4939671ff82/graphic-matroid-parity/sources.sha256). The migration changed the dependency URL in the Lake configuration, lockfile and verifier. The pinned commit and Lean sources are unchanged. The original digest was

```text
6a15e24125ff52d5031b32ebfdb5b11707b8070a7d39a5c9262b09a7a6452897
```

Section 16 now lists the current digest. The historical transcripts have been retained without alteration.

- Mathlib [d13f23b](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612)
- Unweighted linear matroid parity [e239aab](https://github.com/tomabou/linear_matroid_parity_nr32/tree/e239aabf281d5200566e0c545d35a6824c868acb)
- All other package revisions are in [lake-manifest.json](../lake-manifest.json).

## Two kernel checks

Both runs used the same source inventory. The recorded digests before and after each run agreed with the digest above. The two project build directories were separate. A third build began without a local `.lake/build` directory. It compiled the same 3,259 library modules from source. All 3,259 corresponding `.olean` files agreed byte for byte across the three builds. The locked external dependencies and toolchain were shared. Neither command below downloads the mathlib cache. For a clean checkout follow the [build instructions](../VERIFICATION.md) first.

The comparison covers the modules listed in the library inventory. The working directory for `--fresh` also contained 15 older object files without matching project sources. None occurred in the imports of `GMP`. Both other build directories contained exactly the listed project objects. The distribution excludes all build directories.

| Command | Result | Scope |
| --- | --- | --- |
| `bash replay.sh --no-cache --fresh` | Passed | Lean's `leanchecker` from an empty environment, including the imports of the project |
| `bash replay.sh --no-cache` | Passed | [Project replay](../scripts/Replay.lean) with the imported external base of 6,820 modules |
| [Source audit](../scripts/Audit.lean) | Passed in both | 3,259 local modules, 80,618 declaration entries and 50,869 theorem entries |
| [Lean regressions](../Tests) | Passed in both | 172 separate modules, warnings treated as errors |

The records preserve the [full replay](records/fresh.txt), [project replay](records/project.txt) and [clean compilation](records/library.txt) output. The compilation log names its [library inventory](records/library.sha256) by the original temporary filename. It contains one successful compilation line per local library module. The [object checksums](records/modules.sha256) record the observed binary identities. A byte difference on a different host warrants investigation but is not a criterion in the proof.

The [supplementary checks](Supplement.md) cover the 14 test declarations cited by name in the paper and a separate build of the 1,093 imported modules from the linear matroid parity project.

The [extended comparisons](records/extensions.txt) use a [separate list of the example and library sources](records/examples.sha256), sorted by path. Their logs shorten the temporary inventory path to `examples.sha256`. All checksum paths are relative to the project root. After building the library, the checksums can be compared using

```sh
sha256sum --check --quiet docs/records/library.sha256
sha256sum --check --quiet docs/records/examples.sha256
sha256sum --check --quiet docs/records/modules.sha256
```

The full check uses the imported declaration for each name. The local replay used 79,654 distinct local names. There were 964 repeated local entries and 13 local names already present in the base. The script checked 977 additional theorem bodies under fresh names. Lean's replay procedure excludes unsafe or partial declarations. The local accounting recorded 260 such entries. Generated proofs are still checked by the kernel.

Both runs executed the [exclusion check](../scripts/Exclusions.lean). Following types, stored values, mutual blocks and recursor rules from `GMP.main` reached 105,950 names, including 55,477 local names. The union for all thirteen starting points contained 107,302 names, including 56,767 local names. No excluded declaration was reached. This check concerns logical dependencies. It makes no claim about the native code produced by the compiler.

The reported axioms of `GMP.main`, `ProjectReview.verified`, `GMP.guarded`, `GMP.unit_literals`, `GMP.safe_access`, `GMP.simplified`, `GMP.observable`, `GMP.compact`, `GMP.adaptive`, `GMP.sensitive` and `GMP.safeguarded` were exactly `propext`, `Classical.choice` and `Quot.sound`. The audit rejects local axiom declarations and forbidden axiom dependencies. The main theorem has no parameters or remaining solver hypothesis.

## Reading the stored proofs

The [offline navigator](proof-paths.html) displays the references from a fixed snapshot. The [path table](reach.tsv) records a search from six entry points to 186 declarations. Among the 1,116 pairs, 786 have a path through stored values and 330 have no path within the two project module families. Each of the six proofs reaches `GMP.Capped.price_bound`. [This path](price.tsv) gives all seven steps from `GMP.main`. No entry point reaches the dense solver `GMP.Batch.maximum` in this search. See the [method and commands](Referee.md#trace-the-stored-proof-terms) for the scope of this test. These are syntactic references, with no implication that each referenced routine executes on every input.

## Execution checks

Both replays include the [cutoff comparison](Adaptive.md) on 930 valid graphs and seven malformed inputs. The independent checker compared 2,458,531 events at the fixed cutoff and 6,886,848 with the adaptive rule. The latter produced four additional optima before the continuation. The larger comparisons below ran separately using the listed commands. For each run the digests of the 3,271 source files under `GMP/` and `examples/` were checked before and after execution against the release inventory. The malformed cases exercise the command-line parsers.

| Command after `lake env python3 -B` | Inputs | Observation |
| --- | ---: | --- |
| [examples/compare_screen.py](../examples/compare_screen.py) `--extended` | 22,679 valid and 7 malformed | 9,923,479 ordered events, all masks, statuses and counts agreed |
| [examples/compare_certified.py](../examples/compare_certified.py) `--extended` | 22,589 valid and 7 malformed | 30,892,395 ordered events, including all attempted stages |
| [examples/compare_simplified.py](../examples/compare_simplified.py) `--extended --compare` | 22,601 valid and 7 malformed | 61,828,086 fixed-cutoff events and 66,624,810 adaptive events, including simplification and recovery up to the last observed operation |
| [examples/compare.py](../examples/compare.py) `--extended` | 22,578 valid and 5 malformed | All dense solutions matched the optimum size from enumeration, beating the increasing greedy scan on 1,606 inputs |

The first three commands checked the type and order of 169,268,770 scalar operations. Events do not record operands or addresses. Cases recur between commands. The two simplified modes share a single parser check on the seven malformed inputs. On a request to continue, the comparison ends at the transfer to the general procedure.

In the first command, 8,909 cases requested this continuation. Enumeration showed that 7,200 of the provisional masks already had optimal size and 1,633 fell short. The remaining 76 requests came from the separate depth tests.

The dense run used the [Lean reference program](../examples/Reference.lean) on one batch. Before simplification the four stages completed 13,748, 164, 1,629 and 7,046 of the valid cases respectively. In 2 cases the observer requested the general continuation. An unfinished prefix supplies no maximum-cardinality claim. The [worked examples](Certified.md) show the individual trace lengths and their sums.

When [simplifying first](Compact.md) at the fixed cutoff, 3,677 graphs had no surviving label. The four tests then settled 15,948, 2, 1,629 and 1,339 cases, with 6 further inputs reaching the continuation. The adaptive cutoff resolved another 4 and left 2 continuations on the same inputs. [The resumption test](../Tests/Cutover.lean) checks the complete list of 15,487 events for a specified continuation, including the transfer and restoration.

The graph-specific calculations for [seven vertices](../Tests/Crossed.lean), [nine vertices](../Tests/Nine.lean), [thirteen vertices](../Tests/Simultaneous.lean), [nineteen vertices](../Tests/Nineteen.lean), [31 vertices](Quota.md) and [99 vertices](Restart.md) also passed. The [nine-vertex run](../Tests/NineSchedule.lean#L176) connects the 599 scalar events before resumption to one uniform solver and the fixed-record bill for the remainder. In the [31-vertex case](../Tests/QuotaTally.lean#L45) the proof keeps all [nine backend results](../Tests/QuotaRun.lean#L173) and accounts for the same inputs in its bill. The [synchronized run](../Tests/QuotaLedger.lean#L163) executes both scans in [each of 31 rounds](../Tests/QuotaRounds.lean#L120). The nine costs are decomposed into 4,304 fixed-record operations plus the nine search terms and six table terms. These last two sums remain symbolic.

The [weighted sum over lengths](../Tests/ContactSum.lean#L19) uses only progress and distance. Its [application to the reduced driver](../Tests/SquaredLengths.lean#L19) uses the same report as the answer mask and measured cost. [The sharper bound for the final searches](Days.md) counts each entered round using the stopping flag. The [grouped stars](LongRun.md) attain the time bound for the specified implementation, [including its checked version](Sharp.md). Further tests verify [the numerical indices](../Tests/Address13.lean#L64) and [the four tests under permutations of vertex names](../Tests/VertexNames.lean#L54). The finite execution checks complement the theorem for all inputs. Proof verification does not certify editorial correspondence between every sentence of the manuscript and the Lean sources.
