# Checked addresses in the caller and in the sparse library

[`GMP.safe_access`](../GMP.lean#L106) uses one solver for every input. In this version the only index literals anywhere in the code, including the three sparse routines, are zero and one. Dense arrays grow from empty by single appends. All attempted array accesses are in bounds and all divisions have nonzero divisors.

The [statement](../GMP/Bounded/Solver.lean#L17) specifies a unique result and operation list even for malformed inputs. The maximum, mask size and running time are guaranteed for valid inputs. The proof starts with [the initialization and domain checks for the caller](Constants.md) and changes the implementation of the sparse calls. It also gives a uniform time bound with additional charges per visit or event.

## What happens to a stale position

A table of capacity $N$ has $3N$ ordinary cells and an active count $k\le N$. A key $i$ occupies offsets $3i$ for its position and $3i+1$ for its value. The reverse key at position $j$ occupies offset $3j+2$. The [invariant](../GMP/Time/Reserve.lean#L27) only constrains the active prefix and its associated positions.

1. Check $i<N$. Otherwise return zero on a read and leave the table unchanged on a write. No data cell is touched. This covers $N=0$.
2. Read $j$ at $3i$. Test $j<k$. On failure [use zero for the address calculation](../GMP/Bounded/Offsets.lean#L27). Write $d$ for the selected index. The [row bound](../GMP/Bounded/Position.lean#L38) gives $d<N$ in either case since $N>0$.
3. Read the reverse cell at $3d+2$. Accept only if $j<k$ and the retrieved key equals $i$. In particular, the key at row zero can never validate an out-of-range candidate.
4. A [read](../GMP/Bounded/Read.lean#L22) loads the value field and returns that value on acceptance and zero otherwise. A [write](../GMP/Bounded/Place.lean#L60) uses the accepted slot or inserts at $k$. A missing key implies $k<N$ because otherwise [all keys would be present](../GMP/Structures/RawProof.lean#L25). Write the position, the value and the reverse key. Increment the count on insertion.

Every formula for tripling uses two additions, as does adding two. Both require one intermediate assignment. A candidate outside the active prefix enters no address arithmetic. Its value is used in the comparison before the choice of row. The [domain proofs](../GMP/Bounded/Position.lean#L46) and [trace proofs](../GMP/Bounded/Position.lean#L56) apply to arbitrary old contents. A physical buffer can be larger than the requested region.

[The first-write calculation](../Tests/FirstWrites.lean#L107) specifies every destination of an accepted write. Let $j$ be the position of key $i$ in the sequence of previously accepted keys listed once each in order of first appearance. For an absent key, let $j$ be the length of that sequence. The three writes go to $3i$, $3i+1$ and $3j+2$ regardless of the old contents or the values stored by earlier writes. The sequence appears only in the proof. During validation a read can inspect a different reverse cell for a different initial buffer. [Two executions](../Tests/FirstWrites.lean#L145) exhibit this difference and have identical answers and lists of operation kinds.

## Actual instructions

| Request | [Original routines](Model.md) | [Checked routines](../GMP/Bounded/Library.lean#L28) |
|---|---:|---:|
| Reserve | 6 | 8 |
| Read in range | 24 | 36 |
| Read out of range | 24 | 2 |
| Write in range | 36 | 50 |
| Write out of range | 2 | 2 |

The [header](../GMP/Bounded/Offsets.lean#L31) computes the span, saves the base, advances the frontier and clears the count. For reads and writes, [validation](../GMP/Bounded/Position.lean#L15) takes 24 operations in either case. Add the two operations at the entry test and the assignment binding the validated position. A read has nine more operations. A write has 23 more, including three stores and their two connecting assignments. See [`read_length` and `write_length`](../GMP/Bounded/Blocks.lean#L32).

These numbers are consequences of the code. The [execution rules](../GMP/Bounded/Library.lean#L28) require definedness, the answer and the exact ordered events on every representation of the owned table. [The syntax check](../GMP/Bounded/Syntax.lean) excludes sparse calls within each routine and checks the literals on all paths.

## Why the comparison extends to a whole program

The [execution relation](../GMP/Bounded/Program.lean#L49) determines a unique result for any program and input. The [block relation](../GMP/Bounded/Blocks.lean#L16) describes how its trace compares with the original one. The proof builds this relation at the actual sites of the calls. It propagates the equal returned values through [sequencing and branching](../GMP/Bounded/Control.lean), [both forms of iteration](../GMP/Bounded/Iteration.lean) and all the remaining constructors. Each change is confined to its original call.

For the original event list $E$ and the checked list $F$, [`Blocks.lengths`](../GMP/Bounded/Blocks.lean#L44) gives $2|F|\le3|E|$ and $|E|\le12|F|$. The upper ratio comes from the in-range read and the reverse ratio from the rejected read. The [full estimate](../GMP/Bounded/Charge.lean#L21) also covers the structural operations in the caller. Each call to the library has a fixed, loop-free body.

A separate [ownership proof](../Tests/OwnedLibrary.lean#L35) tracks the physical array itself. Its name is preserved on every update, including insertions. The proof checks the layout derivations of all three routines. [Ownership.md](Ownership.md) explains the scope of these annotations.

## A three-call program

The [example](../Tests/Bounded.lean#L18) takes both keys, the new value and the capacity as input. It reserves the table, writes key $i$ and reads key $j$. Two assignments connect the calls. The [execution proof](../Tests/Bounded.lean#L31) derives the entire list, and the [count](../Tests/Bounded.lean#L65) is 96 if both keys are valid, 62 if only the write key is valid, 48 if only the read key is valid, and 14 otherwise. The return value is the supplied value if $i=j<N$ and zero otherwise. The [last test](../Tests/Bounded.lean#L72) uses an arbitrary stale position with equal old data and reverse entries. The [reservation](../GMP/Execution/Table.lean#L35) and [read proof](../GMP/Bounded/Read.lean#L59) allow three independent old values.

