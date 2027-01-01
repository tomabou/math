# Scalar widths, remapped columns and archive storage

## Optional offsets for the field programs

Import [FastLDMI.AxisInventory](../FastLDMI/AxisInventory.lean). The primary model uses a tagged index. For an implementation using a single offset, apply `FastLDMI.AxisInventory.complete h n x y` with the supplied zero-test certificate `h`. It covers the four concrete `fromTest` programs in [the two splices](../FastLDMI/Audit/Field/Boundary.lean), including unchosen arms.

* [Widths](../FastLDMI/AxisInventory/Widths.lean) evaluates 16 affine headers once from the original dimensions. Four literal loads and nine scalar operations per header, plus tabulation, cost **259 extra ticks**. The optional clock adds this cost once to a run.
* [Keys](../FastLDMI/AxisInventory/Keys.lean) assigns literal register numbers. [Inspect](../FastLDMI/AxisInventory/Inspect.lean) builds constructor proofs checked by the kernel. Looking up types and discharging casts occur during proof construction.
* [All](../FastLDMI/AxisInventory/Complete.lean) requires one slot per right injection or sum dispatch. [runBranch_ok](../FastLDMI/AxisInventory/Dispatch.lean) instantiates the scalar comparison with a preloaded register and preserves the result and time. The comparison reuses the temporary move identified by [the control-tree check](../FastLDMI/Audit/Field/Matched.lean).

## The installed heavy solver

Import [FastLDMI.PressAudit](../FastLDMI/PressAudit.lean). In `FastLDMI.PressAudit`, [delivered](../FastLDMI/PressAudit/Delivered.lean) takes the type of right-hand-side columns and the arguments of `Global.Slate.route`. Instantiate the returned statement with the depth used by [the concrete solver](../FastLDMI/Global/Concrete/Root.lean), the packet rows and the cell table. It gives the original sheet and routing time, equality of the acceptance pulse, and [Runs](../FastLDMI/PressAudit/Leaf.lean) for both stages. Each `Runs` witness gives equality of the full `Delivery.leaf` result and time for every column axis and matrix.

* [Archive.routed](../FastLDMI/PressAudit/Archive.lean) uses two [separately initialized banks](../FastLDMI/PressAudit/Banks.lean). Both stores fit the original `Spoke.gather` clock of `4 + 11 * a.len`. The packet carries one reserve to a single acceptance. `Clay.take` writes only this reserve, preserving the live map.
* [installed](../FastLDMI/PressAudit/Installed.lean) traces `Falcon.solve` to the [Egret reads](../FastLDMI/PressAudit/Circuit.lean). With the handles and column number prebound, [gather](../FastLDMI/PressAudit/Column.lean) spends three reads on the remapping, row pointer and entry. [The sequential sweep](../FastLDMI/PressAudit/Sweep.lean) passes one matrix forward. Staged writes preserve unvisited columns. [fill_ok](../FastLDMI/PressAudit/Fill.lean) reuses the updated matrix.
* [Plan](../FastLDMI/PressAudit/Plan.lean) represents the empty source or a materialized `Cove.dock` row. A join forwards one pointer. [Source](../FastLDMI/PressAudit/Source.lean) charges three events for a guarded read with prebound length and ten for the entire shifted [send body](../FastLDMI/PressAudit/Shots.lean). [layers_ok](../FastLDMI/PressAudit/Layers.lean) and [fast_ok](../FastLDMI/PressAudit/Rows.lean) cover normalization and the issued row callback.

## Reused scripts

Import [FastLDMI.FreshArchive](../FastLDMI/FreshArchive.lean) for the implementation that works with any number of calls on the original routing sheet. Apply [`FreshArchive.hardware R z v h s x`](../FastLDMI/FreshArchive/Concrete.lean) with the column type `R` and the arguments of `z.dispatch`. The theorem identifies the [installed controller](../FastLDMI/Global/Concrete/Dispatch.lean) and gives two guarantees.

* `Methods` matches the full result and time of [installation, pivot and refresh](../FastLDMI/FreshArchive/Rig.lean). Each call executes the original plan. [Both script directions](../FastLDMI/FreshArchive/Lineup.lean) and [each recursive stream tail](../FastLDMI/FreshArchive/Build.lean) pass the returned state onward.
* `Packets` matches every emission with the resized device's solver. [`registered`](../FastLDMI/FreshArchive/Emitter.lean) gives `Runs R` for the emitted stage and the rollback stage stored under its root and size.

Here [`rates_ok`](../FastLDMI/FreshArchive/Rates.lean) allocates the writable copy at **each acceptance**, alongside the rates. Five reads, one field load and the extra store fit the 17 body ticks. The original tabulation pays for the other store, loop control and setup. The two array handles occupy separate result registers. [`issue_ok`](../FastLDMI/FreshArchive/Issue.lean) passes the copy to `Archive.imprint`, leaving the original live map intact. This version needs no reserve from `Archive.routed`.

These are local replacements in the pseudocode model. Unchanged routines retain their existing charges. The statements do not include a global heap or alias analysis. See [Updates](Updates.md) for the separate workspace invariant of `Egret.output`.
