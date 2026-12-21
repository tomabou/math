import WLMI.Language.Value

/-! # Transporting scalar entries without changing shapes or tags -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Twin
open Model
variable {F : Type u} {K : Type v}

namespace Value

mutual

def change (f : F → K) : Value F → Value K
  | .unit => .unit
  | .nat n => .nat n
  | .int n => .int n
  | .real w => .real w
  | .bit b => .bit b
  | .field x => .field (f x)
  | .prod x y => .prod (change f x) (change f y)
  | .empty => .empty
  | .full x => .full (change f x)
  | .left x => .left (change f x)
  | .right x => .right (change f x)
  | .stack s => .stack (changeStack f s)
  | .array a => .array (fun i => change f (a i))

def changeStack (f : F → K) : List (Value F) → List (Value K)
  | [] => []
  | x::s => change f x :: changeStack f s

end

theorem changeStack_eq (f : F → K) (s : List (Value F)) :
    changeStack f s = s.map (change f) := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [changeStack,ih,List.map_cons]

end Value

end WLMI.Twin
