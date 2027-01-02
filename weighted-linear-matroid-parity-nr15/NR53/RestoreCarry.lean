import NR53.RollBound
import NR53.Charge

/-! Interface between the computed compact certificate and the
next weighted digit. The work-cost array includes all mark changes. -/
set_option autoImplicit false
namespace NR53.Phase
open Finset Phys.Roll
variable {F : Type} [Field F] [DecidableEq F] {i : Input F} {v z : Mem Bool}

section

structure OptimalMask (i : Input F) (v z : Mem Bool) : Prop where
  pos : 0 < i.rows
  best : BestBasis i.matrix (markedCost i.weight (i.decode z)) (i.decode v)

namespace OptimalMask
variable (q : OptimalMask i v z)
include q

end OptimalMask

end

/-! A deterministic return satisfying the exact size contract
at any digit, once the basis and the marks are known. -/
namespace Trial
variable {t : Trial F} {a : Carry F}

end Trial

end NR53.Phase
