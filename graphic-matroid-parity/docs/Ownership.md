# Array ownership and scalar access

Two questions arise when a proof uses immutable Lean values to describe a mutable algorithm. Could a cheap tuple rearrangement keep both versions of an updated array? Could a single read copy an arbitrarily large nested array? The [scalar grammar](../GMP/Execution/Code.lean#L22) separates borrowing, moving and exchanging. This supplement follows these operations through one execution.

## Which claims have hypotheses?

* For **every code tree**, the [annotated execution](../GMP/Ownership/Program.lean#L18) gives exactly the same output and ordered event list as ordinary scalar evaluation. [Name accounting](../GMP/Ownership/Program.lean#L58) proves that an old name never gains another occurrence in the annotation and the number of names issued is bounded by the length of that same log. Starting with one name for the endpoint array, [this result](../GMP/Ownership/Endpoint.lean#L21) applies directly to the input and output types of the graphic solver, even on malformed inputs.
* To identify **each individual name with a particular array in the value**, [the layout theorem](../GMP/Ownership/Live.lean#L43) takes a separate syntactic typing derivation and a correctly labelled input. It checks the decomposition into products, arrays and scalar fields, including the layouts at subroutine boundaries. [The tests](../Tests/Ownership.lean) supply such derivations for the programs tested here. This supplement does not supply that separate derivation for the entire solver. The solver's result and cost theorem has no layout hypothesis.

Names are annotations used in the proof. A program cannot read them, compare them or exploit a list of names as data. The proof makes no assumption about Lean's native representation of arrays.

## Which references can persist?

A [read view](../GMP/Execution/Wiring.lean#L18) may name the same input twice. It can be used to evaluate a read-only expression. For instance, a subexpression can inspect the length of either half of a duplicated view. A [readable format](../GMP/Execution/Records.lean#L19) permits only indices, flags, field elements, units and products of these. Neither an array reference nor a sparse descriptor has a constructor in this grammar. The [result-format function](../GMP/Ownership/Events.lean#L14) produces a readable format for every scalar expression.

A [transfer](../GMP/Execution/Wiring.lean#L65) controls what survives in a new working tuple. Saving an observation next to the old state requires a readable result. Splitting a pair acts on its two components independently. Rearranging a nested tuple changes the paths to the names. Projection may drop names. The [transfer inequality](../GMP/Ownership/Labels.lean#L147) holds for each name separately.

Suppose an execution starts with next unused name $b$, ends at $e$, and has $L$ events. Write $m_j$ and $m'_j$ for the initial and final multiplicity of name $j$. The [invariant](../GMP/Ownership/Balance.lean#L32) is

$$
 b\le e\le b+L,\qquad m'_j+[j<b]\le m_j+[j<e].
$$

In a sequence of two calls the indicators at the common boundary cancel. A fresh table receives the current unused name and advances the counter by one. Thus $m_j\le [j<b]$ initially implies $m'_j\le [j<e]$ at the end. The proof covers [both loop rules](../GMP/Ownership/Loops.lean), including the last visited state on an early exit.

Two cases are particularly useful for reading the code. The [first call of an invocation](../GMP/Ownership/Live.lean#L21) starts from a scalar observation. It can create arrays, but its result contains none of the caller's old names. In a [framed call](../GMP/Ownership/Live.lean#L28), the parked component stays outside the body and none of its live names can appear in the body result.

The [checked sparse routines](../Tests/OwnedLibrary.lean#L15) also have explicit typing derivations. For [each update](../Tests/OwnedLibrary.lean#L44), the backing array has the same unique name at entry and return. The name counter is unchanged. The proof applies to arbitrary valid representations, with 50 scalar events when the key is in range and two otherwise.

## The stopping tests

Explicit syntax derivations also cover the [reverse scan](../GMP/Ownership/Stops.lean#L56), [size test](../GMP/Ownership/Stops.lean#L61), [two spanning tests](../GMP/Ownership/Stops.lean#L76) and [enumeration](../GMP/Ownership/Stops.lean#L118). The [dispatcher](../GMP/Ownership/Stops.lean#L130) preserves the input and output layouts of any appropriately typed continuation. There are two separate uses of this fact.

- Where the observer succeeds, [any continuation](../GMP/Shortcut/Run.lean) gives that result and trace. Taking the [explicit fallback](../GMP/Ownership/Stops.lean#L139) exhibits a concrete typed program for the entire observed run. This includes every input with at most $L$ labels.
- Beyond the observed part, the global complexity theorem supplies the continuation. A typing statement for the dispatcher alone leaves the typing of that continuation open.

[`Wrappers.pack`](../GMP/Ownership/Reduction.lean) accounts for the separate owner of the array mapping representatives back to original labels. In `Wrappers.restore` the frame rule parks it while the inner program runs. The plans for loops and conditional statements include a proof of their numerical behavior. The lemmas `carried` and `fork` first show that rewriting this proof leaves the program syntax unchanged. [`Wrappers.adaptive`](../GMP/Ownership/Wrappers.lean) checks both sides of the volume test with the same data layout.

The syntax theorems take a typed continuation. At a successful exit the stronger result in [`Agreement.lean`](../GMP/Ownership/Agreement.lean) allows an arbitrary continuation. On any initial bank of owner names, replacing the unreachable code by `Stops.fallback` preserves the entire execution receipt. Hence the output contains one named array and no nested owners in its cells. This assertion uses the successful observation and makes no claim about the layout of code that was never executed.

On a miss, [`Wrappers.resume_events`](../GMP/Ownership/Calls.lean) places the compressed continuation's list of events between the observed prefix and restoration. In particular a run of length $t$ cannot conceal a call of length greater than $t$.

See also the [lower bounds on the number of loads](Locality.md).

## What does one cell operation cost?

The [layout relation](../GMP/Ownership/Layout.lean#L70) assigns a dense array a single header name and a layout for every occupied row. Every unoccupied address has the empty annotation. A sparse array receives a single ownership name. Its physical descriptor still occupies three scalar fields. Scalar fields have no owners.

For a record of fixed scalar width $u$ the access lemmas give the following traces.

| Operation | Scalar events and names |
| --- | --- |
| [Read](../GMP/Ownership/Access.lean#L54) | $u$ loads in the original total semantics. The result contains no owned reference. |
| [Update with retained context](../GMP/Ownership/Access.lean#L63) | $u$ stores. With a well-typed transfer and a valid initial labelling, the selected name occurs once in the input and zero times in the retained component. |
| [Append](../GMP/Ownership/Access.lean#L83) | One length load, $u$ stores, one increment and one length store. The appended row occupies the previously unused position. |
| [Exchange](../GMP/Ownership/Access.lean#L93) | A length load, comparison and guard on every call. A hit adds $u$ loads and $u$ stores. The old cell moves out and the replacement moves in. A miss preserves both inputs. |

The [nested-buffer example](../Tests/Ownership.lean#L19) exchanges one reference and then writes into the returned buffer. The two input buffers may have the same contents. On a hit their ownership names change places and on a miss they stay put. A [second example](../Tests/Ownership.lean#L53) takes two views of one array and passes a scalar length into an allocation subroutine. The two returned buffers contain the same zeros and have distinct names. The examples check the entire event sequence as well as the answers.
