import FastLDMI.Audit.Operands.Cells
import FastLDMI.Audit.Operands.Boundaries
import FastLDMI.Audit.Operands.Stage
import FastLDMI.Audit.Operands.Invoke

/-! # Specializations of function-valued operands

* `project_fields`, `access_fields` — the four field readers and their
  exact loop totals. `routed_engine` and `routed_writer` identify invocation.
* `Orders.compiled`, `Orders.sentinel`, `Orders.use_bucket` — the two
  producers of the Bool-indexed order table and its one-cell query.
* `Tuning.actual_desks`, `Tuning.charged`, `Tuning.body_exact`,
  `Tuning.solve_exact` — paid dimensions and the deferred local call.
* `count_exact`, `copy_exact`, `falcon` — retention of an intermediate
  table, the last write cursor and an explicit length scan.

All names are in the `FastLDMI.Audit.Operands` namespace.
The separate OperandAudit syntax diagnostic uses the algorithmic roots.
-/
