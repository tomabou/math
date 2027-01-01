import FastLDMI.Execution.Vector
import FastLDMI.Execution.Loops
import FastLDMI.Execution.Write
import FastLDMI.Execution.Offsets

/-!
# Lowering the list notation for ranges

`Cursor.counter` identifies a tagged enumeration with the contiguous
interval of its scalar offsets. `walk_exact`, `roll_exact`, `table_exact`,
`bits_exact` and `vector_exact` in the same namespace check the values
and times obtained using a counter. `Sized.build_exact` handles a vector
created from a general list, including the length in its header.
-/
