# Running the integer scaling pseudocode

Import [FastLDMI.DigitSteps](../FastLDMI/DigitSteps.lean). The interpreter and its local correspondence proofs use the namespace `FastLDMI.Scaling.DigitSteps`. The public transport theorems are in `FastLDMI.Global.Program`.

## The correspondence

For every `p : Code f`, input `x`, candidate output `y` and clock `n`, [`code_iff`](../FastLDMI/Audit/DigitSteps/Code.lean) proves

```lean
p.run x y n ↔ (eval p x).value = y ∧ (eval p x).cost = n
```

For every `s : Script P t`, [`script_iff`](../FastLDMI/Audit/DigitSteps/Correct.lean) proves

```lean
t x y n ↔ ∃ l, execute s x y l ∧ ticks l = n
```

The equivalence covers all finite executions in both directions. It preserves the exact clock, including guard tests on the iteration that exits. [`single` and `unique_log`](../FastLDMI/Audit/DigitSteps/Unique.lean) prove uniqueness of the output and the entire log whenever the two callback relations are deterministic. General scripts can diverge. For the actual scaling program, [`optimizer_spec`](../FastLDMI/Audit/DigitSteps/Optimizer.lean) gives existence and uniqueness of the output and log, optimality, and a bound on `ticks` under the single-digit solver contract.

## What the evaluator does

* [`perform`](../FastLDMI/Audit/DigitSteps/Atoms.lean) interprets each constructor of `Atom` directly. It returns a value and exactly one operation record. Small constants carry a proof of the bound 256. A copy of a composite value passes a reference. An input table is a direct-address view on already supplied cells.
* [`eval`](../FastLDMI/Audit/DigitSteps/Code.lean) recursively executes the syntax. The second computation of a sequence gets the first result. A binding passes the saved input and that result. The branch test selects the executed arm using its computed bit. The function `f` in the type of `Code f` only specifies the result.
* [`walk`](../FastLDMI/Audit/DigitSteps/Loop.lean) compares an integer cursor with the bound. Each visit emits four operations in addition to the body, namely the successful check, indexing, one write or Boolean accumulation, and increment. There are also two entry operations, a final failed check and a close. `Visits.length` proves the accounting. [`scan_visits`](../FastLDMI/Audit/DigitSteps/Table.lean) gives the complete ordered list `List.finRange m` even when an earlier bit is false. At size zero only the four fixed operations remain.
* [`tabulate`](../FastLDMI/Audit/DigitSteps/Table.lean) reserves an uninitialized range of addresses. In the model this reservation is a single index addition to advance the free address. The cursor supplies the current length. `prefix_size`, `packed_size` and `tabulate_val` verify the successive append positions, final size and every published entry. Each value is written once before the resulting array can be read. This is an abstract array model. The performance of Lean's allocator and garbage collector is outside it.
* [`execute`](../FastLDMI/Audit/DigitSteps/Script.lean) uses `During` for while loops, with one derivation rule for exit and another for an actual body run followed by the remaining iterations. A local log entry costs one. A `first` or `next` entry contains the arguments, result, clock and a proof of that exact nested execution. Its contribution is precisely that clock. The scaling interpreter treats the nested digit algorithms as calls. Their implementations and bounds are verified in their respective modules.

Logs, log concatenation and the sum `ticks` are mathematical observations of the execution. They require no run-time storage by the pseudocode. The program has no instruction to inspect a log or choose a time. The local interpreter uses neither the denotation nor the original cost formula to run an expression.

## The executed driver

[`driver_iff`](../FastLDMI/Audit/DigitSteps/Driver.lean) specializes the general correspondence to [`Driver.program`](../FastLDMI/ScalingRun.lean). [`schedule`](../FastLDMI/Audit/DigitSteps/Schedule.lean) filters the actual log down to callbacks and halving. It begins with one `first`. For some `k ≤ horizon n W`, it then contains one halving of the common place and one `next` for each of the places `2^k, …, 2`, in that order. When `k = 0` there are no further calls. [`exact_half`](../FastLDMI/Audit/DigitSteps/Schedule.lean) proves positivity, a polynomial magnitude bound and `a = a/2 + a/2` for every operand of a halving in the log. The bounds on the input weights serve only in the proof.

[`Global.Program.weight_steps`](../FastLDMI/Audit/DigitSteps/Boundary.lean) applies this interpreter inside the full physical program. On every skew input it identifies the signed cost table fixed by the reduction. For that one table, the stepped and physical executions agree for **every** result and time. The surrounding reduction, preparation, subcalls and decoding retain their original costed semantics. [`Global.Program.with_steps`](../FastLDMI/Audit/DigitSteps/Transfer.lean) carries the all-input conclusion of the main theorem over to this expansion with the very same program and coefficient. Its conclusion `StepBound` includes the equivalence, unique terminating result and exact clock, original `IntegerSpec`, and the requested asymptotic bound.

## From the raw input through decoding

Import [FastLDMI.WholeLog](../FastLDMI/WholeLog.lean) to include the surrounding Matoya reductions. In this version there is no caller-supplied table of integral weights. [`Global.Program.physical_iff_body`](../FastLDMI/Audit/Whole/Public.lean) proves the following equivalence for every skew input `J`, result `s` and time `t`.

```lean
P.Physical test J s t ↔
  ∃ l, P.body test J s l ∧
    t = (prepareDims P.degree n x y).ticks + 1 + Whole.ticks l
```

The [mixed tape](../FastLDMI/Audit/Whole/Tape.lean) records each `LDMI.Event` and each scaling operation or certified digit call. Its clock sums those entries. A reduction event always contributes one. [`Whole.splice`](../FastLDMI/Audit/Whole/Splice.lean) requires genuine `LDMI.Code.Exec` derivations on the two sides of the embedded routine. [`join_matoya`](../FastLDMI/Audit/Whole/Connect.lean) checks the seven connecting operations in sequence against the original pair and sequence semantics.

1. [`outer`](../FastLDMI/Audit/Whole/Equivalence.lean) executes the front reduction on the original arrays with signed input weights stored as denominator-one slots. It retains the expanded input for the last decoding step.
2. [`pass`](../FastLDMI/Audit/Whole/Pass.lean) computes the scalar one and calls the padding and preparation program. Its returned frame is saved. Its matrix, dimension and weight cells feed the signed solver. [`payload`](../FastLDMI/Audit/Whole/Integral.lean) views those cells by their numerator fields. The theorem `prep_slots` proves that every valid preparation run returned denominator-one scalars and the required physical matrix. The view requires neither a traversal nor a comparison of the tables.
3. `reservedScript` executes the dimension multiplication, the scaling program and the final mask projection under the same digit interpreter. The finishing code reads the mask, handles padding and decodes the saved frame. The outer postprocessor receives that result and the retained expanded input, returning infeasibility or the public choice with both private witnesses.

[`Global.Program.recorded`](../FastLDMI/Audit/Whole/Record.lean) packages setup and the mixed tape in a journal. The first component is the exact value and elapsed count of `prepareDims`, whose output instantiates the controller in `P.pages`. The tape starts with one move into the reduction. `physical_iff_recorded` identifies the public clock with `Journal.total`. The body equivalence above also lets a separate setup interpreter be substituted by proving agreement with `prepareDims`.

[`recorded_order` and `recorded_half`](../FastLDMI/Audit/Whole/Calls.lean) recover the invocation order and prove exact divisibility directly from this joint journal. These are consequences of a run. The execution rules perform no integrality, scheduling, skewness or optimality checks on whole inputs.

[`Global.Program.with_journal`](../FastLDMI/Audit/Whole/Transfer.lean) proves the all-input guarantee with the same coefficient and a unique pair consisting of the answer and the **entire journal**. [`Global.Concrete.compiled_fixed`](../FastLDMI/Audit/Whole/Compiled.lean) supplies the requisite determinism for every admissible tuple of finite settings. The theorem `Global.Concrete.journals` combines this with the existence of such settings for the two search implementations. The journal retains nested digit receipts at the interface of the scaling language. The inner algorithms still execute under their own proved cost semantics.
