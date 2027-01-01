import FastLDMI.Execution.Calls

/-!
# Stack and ticket representation

`Blocking.Tree.Front.install_exact` and `pair_spec` handle the ordered
position lists held by groups. `push_time` gives the cost of saving
a new sequence above a shared stack. `walk_exact` handles every path
explored, including multiple nested speculative descents.

`start_period` combines the descent and the paid query-sheet traversal
at their actual call site. `restore_trial`, `sync_exact`, `keep_exact`
and `drop_exact` give the corresponding equations for both outcomes.
All equations preserve the clock as well as the result.
-/
