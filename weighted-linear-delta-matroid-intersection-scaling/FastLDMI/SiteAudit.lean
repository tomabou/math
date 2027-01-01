import FastLDMI.Audit.Sites.Expand
import FastLDMI.Audit.Sites.Align
import FastLDMI.Audit.Sites.Flat
import FastLDMI.Audit.Sites.KeyDale
import FastLDMI.Audit.Sites.Callbacks
import FastLDMI.Audit.Sites.Cull
import FastLDMI.Audit.Sites.Origin
import FastLDMI.Audit.Sites.Installed
import FastLDMI.Audit.Sites.FlatZone
import FastLDMI.Audit.Sites.Carry
import FastLDMI.Audit.Sites.AlignZone

/-!
# Cached row lists in the costed balanced algorithms

All the results below are in `FastLDMI.Audit.Sites`. Equalities between
the outputs of procedures in inductive rules bind the actual outputs
of subcalls. No test compares arrays or functions. Projection to a list
of sites, a set or a family of callbacks means forgetting storage fields.

* `fresh_iff` simulates `DNS.Fresh` on an explicit ordered list. Its
  `FreshRows` and `ChainRows` recursions have no ambient axis parameter.
  `fresh_list` gives existence, the slice invariant and the original
  quadratic bound. `indexed_fresh` and `indexed_split` also account for
  building each inverse dictionary from arbitrary stale buffers.
* `build_iff`, `strip_iff` and `flat_iff` use these same pointers at the
  terminal-flag builder, strip and flat-star entry points. `setup_exact`
  expands the packed rows, owners, masking and tag list into loops.
* `expand_iff` starts with the blocking tree's charged enumeration.
  `PutRows.retain` identifies every installed descriptor. `align_iff`
  consumes the installed header on replay. The two-row read agrees with
  `Front.pair_spec` and `readTwo_iff` under the site invariants.
* `single_keys` and `many_keys` account for child masks, including
  the reversible row edits in `edit_exact` and `maskCall_exact`.
  `dune_iff` supplies the large-site forest and many-source tail.
* `packedEngine_exact` and `bakeLoop_iff` expand both evaluator and
  recovery closures into the charged scans. `warm_iff` covers the
  many-source initialization from arbitrary storage. `idleCell_exact`
  and `advanceCell_exact` implement free-symbol tests by bit reads.
* `axisAt_exact`, `beginAt_exact` and `mountAt_exact` produce the
  compact address ranges within the existing setup charges.
* `stored`, `Stored.build` and `Stored.plant` allow arbitrary old data
  outside the written normal coordinates. `BuildRows.locality`,
  `PlantRows.locality` and `SolveRows.locality` prove local dependence
  for both engine construction and subsequent measured evaluations.
  `wrapImpulse_exact` permits a local scratch row for every impulse.
  `machine_local_iff` includes the sparse writes to the source array
  and zero query buffer with no prior initialization.
* `HarvestRows.locality` and `carry_local` give the corresponding
  guarantees for the flat and strip solvers. `installed_patch` and
  `installed_align` show that subsequent direction computations on
  the retained header also tolerate arbitrary off-site row contents.
* `dale_keys_iff` starts at the ambient survey, retains local and global
  descriptors, branches on the charged flag and executes the selected
  callback. The equality is for both the complete folio and the total
  elapsed time of the original execution, on its stated input domain.

These simulation theorems are supplementary. They reuse the execution
relations occurring in the main algorithm and leave its costs unchanged.
-/
