import FastLDMI.Execution.Recording.Attempt
import FastLDMI.Execution.Recording.Labels

/-! # The line and every local calculation operand -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

def line (K : Type) : Saved.Line m i K n → Datum K
  | .unit a => .pair (.natural 0) (record K (a))
  | .mount a => .pair (.natural 1) (record K (a))
  | .grid a b => .pair (.natural 2) (record K (a,b))
  | .pivot a b => .pair (.natural 3) (record K (a,b))
  | .update a b c => .pair (.natural 4) (record K (a,b,c))
  | .probe a b => .pair (.natural 5) (record K (a,b))
  | .search a b c d e => .pair (.natural 6) (record K (a,b,c,d,e))
  | .price a b c => .pair (.natural 7) (record K (a,b,c))

instance : Layout K (Saved.Line m i K n) where
  write := line K
  faithful := by
    intro x y h
    cases x <;> cases y <;> simp_all [line]

end
end FastLDMI.Recording
