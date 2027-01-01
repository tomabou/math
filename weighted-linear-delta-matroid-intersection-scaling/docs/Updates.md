# Array updates and retained values

## Scope

The execution model charges high-level scalar operations. An array value in the mathematical semantics describes its current contents. Operationally a reference to a table is one value, as is a reference to an immutable row. Reading or overwriting an entry costs one elementary memory operation. Reference access, sequencing and control have their own charges. In [Pulse.Core](../FastLDMI/Pulse/Core.lean), for example, `read` costs three units and `put` costs four.

For an in-place table, `Function.update` describes the value after one store. After an overwrite the algorithm must use the new version. A caller needing earlier data has to read it before the overwrite, preserve immutable records, make a paid copy, or pay for a persistent representation. A row store into a two-dimensional table can replace one row reference. Constructing that row still requires its own charged operations. Distinct mutable output rows occupy distinct workspaces. A retained immutable row may have many readers.

The review used a snapshot of elaborated definitions reachable from `FastLDMI.Executes`. It identified 72 definitions containing `Pulse.put` and 99 containing `Function.update`, including `Pulse.put` itself. These counts describe syntax and include definitions used to state invariants. The source review examined producer and consumer patterns, including use of an earlier argument after a recursive call and sharing between row directories. The accompanying theorems address particular uses. There is no whole-program alias analysis or machine-level memory model in the main theorem.

## Two checked replacements

Import [FastLDMI.MutationAudit](../FastLDMI/MutationAudit.lean). The following theorems are in `FastLDMI.Audit.Mutation`.

* [`Rows.run_eq`](../FastLDMI/Audit/Mutation/Shear.lean) gives equality of complete pulses, including their times, for every input of [`Shear.run`](../FastLDMI/Shear/Run.lean). The original return path passes the earlier matrix to [`deliver`](../FastLDMI/Shear/Return.lean). The replacement reads a single row reference **before** descending in the branch that needs it. The other branch never needs that reference. [Sparse hits](../FastLDMI/Shear/Sparse.lean) tabulate fresh rows and replace their directory entries. The new return path receives no old matrix directory.
* [`Scratch.evaluate_time` and `Scratch.evaluate_ok`](../FastLDMI/Audit/Mutation/Egret.lean) allow the heavy-search output workspace to have arbitrary initial contents. [`Egret.output`](../FastLDMI/Egret/Values.lean) uses a zero function in its specification. The replacement writes the listed public labels and the designated pivot. Its clock is identical, and it satisfies the complete [`Values` contract](../FastLDMI/Ibis/Publish.lean). This equivalence applies to the specified observations. Unused positions may differ.

## Other patterns reviewed

| Use | Operational interpretation and evidence |
| --- | --- |
| Nested array writes | [`Slate.record`](../FastLDMI/Global/Slate/Index.lean) reads a row, stores one cell and installs the row reference. `record_time` is 13, and `same` and `other` characterize the affected address. `empty` tabulates the directory and each row. [`TS2.Write.store`](../FastLDMI/TS2/Write/Cell.lean) handles two separate tables prepared by [`init`](../FastLDMI/TS2/Output/Initial.lean). |
| Sequential row and column work | [`Adapt.appendStage`](../FastLDMI/Adapt/Sparse.lean) copies its working row before [local edits](../FastLDMI/Adapt/Local.lean). [Grid initialization](../FastLDMI/Global/Grid/Begin.lean) tabulates each row used by [`fillRow`](../FastLDMI/Global/Grid/Fill.lean). [`Batch.dense`](../FastLDMI/DTree/Dense.lean) computes the new column values before changing rows. |
| Read-only history | [`Pulse.history`](../FastLDMI/Pulse/History.lean) changes its outer directory. [`writeGroups` and `writePtr`](../FastLDMI/Canopy/Track.lean) tabulate each published row from the preceding one. [`Spool.step`](../FastLDMI/Spool/Step.lean) explicitly copies both factors of a new pending term. |
| Source and destination both needed | [`Tiny.sweep`](../FastLDMI/Tier/Tiny/Sweep.lean) calls [`clone`](../FastLDMI/Tier/Tiny/Clone.lean) before editing the output workspace. The matrix of the clone is initialized by `fill`, justified by the zero-matrix precondition. [`Tape.move`](../FastLDMI/Global/Tape/Apply.lean) alternates two directories. [Initial preparation](../FastLDMI/Global/Cache/Base.lean) and [pivot refresh](../FastLDMI/Global/Tape/Pivot.lean) build the transposed table with [`Pulse.flip`](../FastLDMI/Pulse/Matrix.lean), a nested tabulation. |
| Reused buffers | [`Egret.restored`](../FastLDMI/Egret/Launch.lean) proves that the scratch workspace cleared by `dispatch` returns to zero. [`Activation.loadCash`](../FastLDMI/Blocking/Pipe/Scalar/SweepRun.lean) copies input cursors and allocates the remaining tables before the sweep. |
| Earlier versions remain accessible | [`Sparse.lookup_exact` and `Sparse.edit_exact`](../FastLDMI/Blocking/Access.lean) identify both results and costs with [binary-trie operations](../FastLDMI/Blocking/Trie.lean). [`HI.Overlay.correct`](../FastLDMI/HI/Overlay.lean) proves the timestamped row and column representation. [`refreshTime`](../FastLDMI/HI/Code/Cost.lean) includes directory scans and both new lines at each marked index. |

Additional checks cover [tabulation at consecutive addresses](../FastLDMI/Execution/Write.lean) and [typed cells written before use](../FastLDMI/Execution/Typed.lean). These statements concern the pseudocode clock.
