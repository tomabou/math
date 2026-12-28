import GMP.Execution.Direct
import GMP.Execution.GuardedTable

/-! # Checking the guarded and unguarded sparse routines -/

namespace GMP.Execution.Direct

#check routines

theorem guarded (F : Type) :
    code (Table.header F).protect = true ∧ term (Table.readCells F).protect = true ∧
    code (Table.writeCells F).protect = true :=
  ⟨rfl,rfl,rfl⟩

end GMP.Execution.Direct

