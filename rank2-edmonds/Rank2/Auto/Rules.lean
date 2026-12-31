import Rank2.Online.Branch

/-! When comparing generated evaluators, the second budget counts
fixed control steps at a node whose old cost could have been zero.
The multiplier applies to the executed path only. -/
set_option autoImplicit false
namespace Rank2.Online.EC
variable {A B : Wire} {p : Code A B} {c a b : ℕ}

@[macro_inline] def up (e : EC p c a) (h : a ≤ b) : EC p c b :=
  e.mono le_rfl h

end Rank2.Online.EC

