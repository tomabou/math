# Verifying *Finding Pfaffian Orientations in Polynomial Time*

[Theorem](../PfaffianRecognition/Main.lean#L120) · [Paper](../paper/main.pdf) · [Paper and source record](../paper/RECORD.md) · [論文と Lean の対応](Lean-map-ja.md)

## Reproduce the checks

Use Bash, Git and [elan](https://github.com/leanprover/elan). Keep the three sibling directories `pfaffian-recognition`, `edmonds-coefficient-rank` and `determinant-sum-pit` together. The two existing projects are from [tomabou/math at 0fb0257](https://github.com/tomabou/math/tree/0fb0257f21e49a065c55e2165f4d4f2f2e112b3c). The standalone Lean source archive includes their root modules and Lake configuration. On a new machine, the toolchain and pinned dependencies need an initial download.

From the repository or source archive root, run

~~~sh
cd pfaffian-recognition
bash scripts/verify.sh --cache --fresh
~~~

The [verification script](../scripts/verify.sh) builds the project with Lean warnings treated as errors, inspects the local declarations, checks examples and replays all local modules with `leanchecker`. The optional `--cache` flag requests cached mathlib modules and falls back to building if the cache command fails. The optional `--fresh` flag also replays the transitive imports of `PfaffianRecognition` starting with an empty kernel environment.

For a shorter first pass, the following commands work inside `pfaffian-recognition` after dependencies are available.

~~~sh
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
lake env lean -DwarningAsError=true scripts/Examples.lean
~~~

The [toolchain](../lean-toolchain) selects Lean 4.28.0. The [Lake manifest](../lake-manifest.json) pins [mathlib v4.28.0](https://github.com/leanprover-community/mathlib4/tree/8f9d9cff6bd728b17a24e163c9402775d9e6a365) and its Git dependencies. Running `lake update` changes the reproducibility conditions.

## Source snapshot and trust boundary

The [source list](lean-sources.sha256) contains 158 hashes. These cover the 35 local proof modules, the two Lean checks, the verification script, all three projects' Lake files and toolchains, and both siblings' root Lean modules. Its own SHA-256 is `602649b80c04925e98768eb8a17f2c0e1fcf45d7149374ceaf83cb7acc38c4db`. With LF line endings and GNU coreutils, check the snapshot inside `pfaffian-recognition` using

~~~sh
sha256sum docs/lean-sources.sha256
sha256sum -c --quiet docs/lean-sources.sha256
~~~

[Audit.lean](../scripts/Audit.lean) checks that the entry point imports every local module. In this snapshot it inspects 1,026 declarations in 35 modules. All axiom dependencies belong to `propext`, `Classical.choice` and `Quot.sound`. In particular there is no `sorryAx`. The audit allows three compiler-generated recursion helpers ending in `._unsafe_rec` outside the dependency closure of the main theorem. It rejects other unsafe or partial declarations. The [tactic generating uniformity proofs](../PfaffianRecognition/UniformRules.lean) builds proof terms that Lean checks.

## What the theorem quantifies over

[`Pfaffian.pfaffian_recognition_in_p`](../PfaffianRecognition/Main.lean#L120) chooses one plan, an initialization procedure, two instruction templates and a polynomial. These five objects are fixed for every input size. There is no input-dependent oracle or separate advice string for each length.

* `Graph n m` is an array of $m$ pairs from `Fin n`. Vertices are explicitly listed. Ordinary parsing checks index ranges. The [program](../PfaffianRecognition/Answer.lean#L18) checks endpoint order and duplicate edges. There is an [encoding for every labelled simple graph](../PfaffianRecognition/Matching.lean#L22).
* [`Yes` and `Spec`](../PfaffianRecognition/Answer.lean#L46) express membership and witness validity. The sign is the [integer unit](../PfaffianRecognition/Sign.lean#L203) obtained from a permutation and oriented edge factors. Partner permutations [correspond bijectively](../PfaffianRecognition/Matching.lean#L80) to mathlib's perfect matchings. Enumeration in the specification and determinant proof incurs no search over matchings in the algorithm.
* The [plan](../PfaffianRecognition/Search.lean#L16) uses [`cover_exists`](../../edmonds-coefficient-rank/BDReduction.lean#L125) at $(d,h_0)=(2,1)$ to maximize rank and $(2,2)$ to test all rows. Once chosen, the finite tests are constants. The proof establishes existence of finite programs. It does not extract a concrete test list, a numerical exponent or a practical graph solver.
* [`RunsIn`](../PfaffianRecognition/Main.lean#L89) couples each result to the same [closed program interpreter](../../edmonds-coefficient-rank/ModelMachine.lean#L196) whose steps it bounds. It bounds initialization, generation, static work, instruction leaves, executed steps and [counter bit lengths](../../edmonds-coefficient-rank/ModelIndexBits.lean#L44). The polynomial is evaluated at $n+m$.

## Why the existing results apply

[Equation (5)](../PfaffianRecognition/Response.lean#L47) absorbs the full edge weights, including the base contribution. [`fits_objective`](../PfaffianRecognition/Response.lean#L94) proves degree at most two in the sense of [`Fits`](../../edmonds-coefficient-rank/BDFits.lean#L18), a linear combination of products of two letters, where the constant one is allowed. [`center_complete`](../PfaffianRecognition/Search.lean#L95) directly applies [`Journey.hits`](../../edmonds-coefficient-rank/BDSearch.lean#L79) to the path provided by [`WS.saturate_ok`](../../edmonds-coefficient-rank/WSJourney.lean#L81).

The regular base is justified by [`iterate_correct`](../../edmonds-coefficient-rank/Algorithm.lean#L151) whenever a perfect matching exists. A violated equation already supplies such a matching. With no perfect matching, [the matching expansion](../PfaffianRecognition/Paper.lean#L43) makes every test zero and the program returns a valid orientation. Even at a singular evaluation, the algorithm uses determinants and differences. The project reuses [certified determinant evaluation](../../determinant-sum-pit/PITDetCost.lean#L121) and polynomial bounds from the fixed-sum project. The number of crossing pairs is unrestricted.

## From programs to bit complexity

The [arithmetic backend](../../edmonds-coefficient-rank/SCBackend.lean#L62) represents elements of $\mathbb F_2(t)$ using fraction buffers of binary coefficients. [The compiled program](../PfaffianRecognition/Program.lean#L54) constructs the power grid and performs all its scalar operations over `ZMod 2`. It charges control, array operations and index arithmetic. [Uniform generation](../PfaffianRecognition/UniformProgram.lean#L65) preserves every opcode, operand and address layout when [type indices are erased](../PfaffianRecognition/UniformSyntax.lean#L36). Numerical operands come from [fixed header expressions](../../edmonds-coefficient-rank/ModelPoly.lean#L30) in the dimensions using constants, addition and multiplication.

The following simulation is the ordinary mathematical argument in Section 4. Lean verifies the closed programs and bounds. It does not instantiate mathlib's `TM2ComputableInPolyTime`.

1. Read the explicit graph and check the syntax. A standard encoding with a record for every vertex and edge has length at least $n+m$ up to a constant factor. Generate the finite tree and its numeric fields. Its shape is fixed and each field has polynomial size.
2. Represent pairs and options by tagged records, and arrays by records indexed by their finite layouts. Use references to previously stored values. Every table entry has a charged visit and write. A call can create a bounded number of records in addition to those of its subcalls. Sequencing and argument passing can share records. With this fixed tree, structural bookkeeping adds at most a constant factor per visited instruction or iteration. The [enumeration order](../../edmonds-coefficient-rank/ModelEnum.lean#L254) uses only bounded counters, pairs and option tags.
3. A length bound polynomial in $n+m$ now holds for every counter, stored address and record. Operations on binary field elements require constant size. A tape machine can perform a lookup by scanning the polynomially many records and can perform each counter operation in polynomial time. Extracting the $m$ output bits also takes polynomial time. Thus the interpreter bound gives an ordinary deterministic polynomial-time algorithm for the explicitly encoded problem.

## Examples and a separate finite check

[Examples.lean](../scripts/Examples.lean) proves that reversing only edge $02$ works for $K_4$, gives the singular evaluation $D=0$ and $P_u=1$, and proves the $K_{3,3}$ obstruction by six equations. It also covers the empty vertex set, all edgeless graphs and a repeated edge.

In a full repository checkout, `python3 scripts/check-small.py` runs an optional independent check with Python 3.10 or newer. It compares direct signed permutations for all orientations with equations (1) and (7), including the returned witness, on all 33,868 labelled simple graphs of orders zero through six. For order six, 32,227 graphs qualify and 541 fail. This test enumerates perfect matchings and bypasses the common center search. It is separate from the Lean proof.
