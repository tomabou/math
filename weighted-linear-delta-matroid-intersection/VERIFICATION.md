# Verification record

[Manuscript](paper/paper.pdf) · [Public theorem](LDMI/Main.lean#L22) · [Reproduction script](scripts/verify.sh) · [Source manifest](PROOF-SHA256SUMS)

## Scope

Theorem 1.1 of the manuscript corresponds to `LDMI.weighted_ldmi`. In Lean, `Input.Good` requires both matrices to be alternating. This hypothesis guards the claim about the result. The unique execution and the operation and storage bounds apply to all matrices of the given shapes. The weights and representation coefficients can have different types.

The resource claims use the event and storage semantics in Section 9. They concern one execution of the specified program. Timings for compiling or evaluating Lean have a different meaning. The parity reduction in Corollary 1.2 and the note on rational weights in Section 9.5 are mathematical deductions in the paper. The public theorem does not claim a bit bound for rational matrix entries.

## Local checks on 20 December 2026

The check used Lean 4.28.0 on x86-64 Linux and the mathlib revision in [lake-manifest.json](lake-manifest.json). The 168 Lean files consist of the [root import](LDMI.lean), 165 modules in [LDMI/](LDMI/) and two standalone checking files. The manifest also covers the toolchain, Lake configuration and package lock.

| Check | Observation |
|---|---|
| `sha256sum -c PROOF-SHA256SUMS` | All 171 inputs matched. |
| `lake build` | Completed all 1,813 jobs, including dependencies. |
| [Axiom audit](Audit.lean) | `LDMI.weighted_ldmi` depends on `propext`, `Classical.choice` and `Quot.sound`. |
| [Regression theorems](Checks.lean) | The characteristic-two case, zero matrices with arbitrary twists, and the signed-weight example in the introduction passed. |
| Empty input over the rationals | The evaluator returned `(some (∅, ∅, ∅), 8621, 10933)`. |
| LeanChecker | All 166 library modules passed, including the import-only root, `LDMI.Uniform` and the 164 modules in 21 groups. |

To repeat the checks with the pinned dependencies, run the following from the project directory on Linux with Git and elan available.

```bash
sha256sum PROOF-SHA256SUMS
sha256sum --check --quiet PROOF-SHA256SUMS
bash scripts/verify.sh
```

Compare the first line of output with the digest in Section 10.2. Both standalone Lean files are checked with `-DautoImplicit=false -DwarningAsError=true`. A single replay of the entire namespace exceeded the available memory during local testing. The script replays the import-only root separately, isolates [Uniform](LDMI/Uniform.lean), then processes at most eight remaining modules per invocation. The kernel checks each module against its imports. This uses Lean's own kernel and trusts the imported dependencies.

## How to read the examples

The output of `ExampleRun.inspect` in [Checks.lean](Checks.lean) gives the answer, trace length and input words plus peak reservation, in that order. In particular, `some (∅, ∅, ∅)` is a solution. Only `none` means that no common feasible set exists.

- The introduction's two alternating blocks appear as `Checks.paired`. The proof `Checks.choices` identifies exactly two triples, and the following theorem shows why the weight sign changes both private witnesses.
- Example 5.3 uses two zero matrices with one public index. The theorem following `Checks.reg_zero` proves the more general statement that the public twists have to agree. If they agree, the two private twists fix both witnesses.

### One public index

After `lake build`, [scripts/example.sh](scripts/example.sh) runs the actual solver on two zero matrices of order one over the rationals, with weight +1 and no private indices. Each selected principal submatrix must be empty. Thus a successful public set must equal both public twists. These cases are independent of the build and can take several minutes in Lean's evaluator.

| Command | Left twist | Right twist | Answer | Events | Input + peak words |
|---|---|---|---|---:|---:|
| `bash scripts/example.sh full` | {0} | {0} | `some ({0}, ∅, ∅)` | 3,202,276 | 4,957,515 |
| `bash scripts/example.sh empty` | ∅ | ∅ | `some (∅, ∅, ∅)` | 219,406,811 | 25,728,054 |
| `bash scripts/example.sh conflict` | {0} | ∅ | `none` | 130,294,951 | 16,349,080 |

The last two rows correspond to Example 5.3. With both twists full, the positive-weight change of variables cancels both twists and there are no mandatory roots. This explains why the first instance takes fewer events even though all three have the same dimensions. The numbers are observations in the model of Section 9.

## Reading earlier section references in the source

Six source comments use the numbering of an earlier derivation. The proof files are preserved byte for byte. Use this table with the module guide in Section 10 of the paper.

| Source | Comment | Present paper |
|---|---|---|
| [Blocks](LDMI/Blocks.lean#L148) | §1.2 | §3.1, simultaneous row and column additions |
| [Dual](LDMI/Dual.lean) | §3.3 | §3.3, the cut inequality |
| [Graft](LDMI/Graft.lean) | §6.2 | §4.2, the in-place form of the graft |
| [Repair](LDMI/Repair.lean) | §8.3 | §6.3, the two repair passes |
| [Route](LDMI/Route.lean) | §11 | §4.6 and §8, fixed holes and internal witnesses |
| [External](LDMI/External.lean) | §11.3 | §8.2, excluding external exchanges during repair |

## Manuscript review

An AI-assisted internal review compared the exposition with the proof and program. It identified the following points for clarification, incorporated in the manuscript.

- **Route uniqueness.** Section 4 specifies admissibility at positive-price descendants. Tight edges alone do not bound how many times a matching crosses a blossom.
- **Choice order.** Sections 3.4 and 4.3 separate scans that retain the last eligible coordinate from the first admissible contact or growth.
- **Rebuilding.** Sections 7 and 8 fix the site throughout an interval. Preservation for finite prefixes justifies the next launch without assuming termination.
- **Cost of routing.** Section 9.4 counts both temporary directions of the route table and explains how each cell is obtained from ownership and mask data.

These checks test agreement between the paper and this snapshot. They do not constitute external peer review or establish priority.
