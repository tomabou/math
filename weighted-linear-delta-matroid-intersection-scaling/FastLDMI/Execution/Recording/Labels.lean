import FastLDMI.Execution.Recording.Tags
import FastLDMI.Execution.Recording.Digits
import FastLDMI.Execution.Recording.Arrays
import FastLDMI.Execution.Listing.Label

/-! # Method labels and nonrecursive event data -/

open LDMI
namespace FastLDMI.Recording
noncomputable section

set_option synthInstance.maxSize 3500
set_option maxRecDepth 5100
set_option maxHeartbeats 520000
set_option linter.unusedSectionVars false

universe u v
variable {K V W T I : Type} {A : Type u} {B : Type v} {n m i : ℕ}

open CallTree
def simple (K : Type) : CallTree.Simple → Datum K
  | .reduction a => .pair (.natural 0) (record K (a))
  | .digit a => .pair (.natural 1) (record K (a))
  | .control a => .pair (.natural 2) (record K (a))

instance : Layout K (CallTree.Simple) where
  write := simple K
  faithful := by
    intro x y h
    cases x <;> cases y <;> simp_all [simple]

def label (K : Type) : Listing.Label i → Datum K
  | .harvest => .pair (.natural 0) .empty
  | .rebuild => .pair (.natural 1) .empty
  | .watch a => .pair (.natural 2) (record K (a))
  | .batch a => .pair (.natural 3) (record K (a))
  | .prepare a => .pair (.natural 4) (record K (a))
  | .sizes => .pair (.natural 5) .empty
  | .individual => .pair (.natural 6) .empty
  | .trial a => .pair (.natural 7) (record K (a))
  | .advance => .pair (.natural 8) .empty
  | .high => .pair (.natural 9) .empty
  | .low a => .pair (.natural 10) (record K (a))

instance : Layout K (Listing.Label i) where
  write := label K
  faithful := by
    intro x y h
    cases x <;> cases y <;> simp_all [label]

variable {X Y : Type}
def page (K : Type) [Layout K X] [Layout K Y] : Listing.Page.Arg X Y → Datum K
  | .start a b => .pair (.natural 0) (record K (a,b))
  | .expand a b => .pair (.natural 1) (record K (a,b))
  | .commit a b c => .pair (.natural 2) (record K (a,b,c))

instance [Layout K X] [Layout K Y] : Layout K (Listing.Page.Arg X Y) where
  write := page K
  faithful := by
    intro x y h
    cases x <;> cases y <;> simp_all [page]

end
end FastLDMI.Recording
