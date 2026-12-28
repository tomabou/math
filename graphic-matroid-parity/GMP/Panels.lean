import GMP.Panels.Cumulative
import GMP.Panels.Permission
import GMP.Panels.Hit
import GMP.Panels.Readback
import GMP.Panels.Pass
import GMP.Panels.ShortRun

/-!
# Binary root panels

GMP.Panels.Program.cumulative_sweep is the dense numerical reference
theorem for arbitrary rectangle widths. GMP.Panels.Stack.Arena.Runs.pass
is the scalar-cost theorem for a checked capped sweep. It accounts for
the actual matching output mask and assumes the numerical and realization
contracts of the chosen backend. GMP.Panels.Stack.Arena.Law.pass reduces
these contracts to the classified search operations and commitment.
-/
