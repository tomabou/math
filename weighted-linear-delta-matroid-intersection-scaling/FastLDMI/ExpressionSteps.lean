import FastLDMI.Execution.Expression.Bound
import FastLDMI.Execution.Expression.Cells
import FastLDMI.Execution.Expression.SumCursor

/-!
# Executing the digit-entry language

The evaluator `FastLDMI.Steps.runEntry` returns actual data and events.
Theorems `entry_exact` and `entry_iff` identify both components with
the indexed semantics. `entryCells_view` gives the corresponding stored
table for every tagged key. `first_entry` and `carry_entry` bound the two
digit programs and show that neither divides nor tests field elements.
-/
