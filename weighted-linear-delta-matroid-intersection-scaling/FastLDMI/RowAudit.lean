import FastLDMI.Execution.Rows.Joint
import FastLDMI.Execution.Rows.Turn
import FastLDMI.Execution.Rows.Emit

/-!
# Bounded addressing for the subtree catalogs and masks

All results are in `FastLDMI.Global.Slate.Rows`. The representation map
`limit` is used only in statements and proofs. Each `Table v A` contains
`v.len` rows, each of length `v.len+1`.

* `create_exact`, `get_exact` and `set_exact` preserve the clock.
* `book_search` passes the table created in the first sweep to the next.
* `consume` connects mask reads to the list of stages withdrawn.
* `archive_ok`, `atLeaf_eq`, `load_eq` and `emit_ok` cover installation
  and lookup of individual cells.
* `prepared`, `readout`, `formed` and `indexed` justify the addresses in
  these uses of tables indexed by cardinalities.
-/

