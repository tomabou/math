import FastLDMI.Execution.Stored.Recipe

/-! # Every stored computation has finite dependency depth on a finite axis -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}

variable [Fintype V]

/-- Logical dependency depth. It is not evaluated by the program. -/
def Recipe.depth : Recipe V W K → ℕ
  | .leaf _ _ _ => 1
  | .node _ _ _ _ r => (Finset.univ.sup fun i => (r i).depth) + 1

theorem Recipe.child_lt (v : Axis V) (w : Axis W) (p : Slate.Plan V W K)
    (D : List (W → K)) (r : V → Recipe V W K) (i : V) :
    (r i).depth < (Recipe.node v w p D r).depth :=
  Nat.lt_succ_of_le (Finset.le_sup (f:=fun j => (r j).depth) (Finset.mem_univ i))

/-- A bound common to a finite row of entries always exists. -/
theorem bounded_depth (r : V → Recipe V W K) :
    ∃ h : ℕ, ∀ i, (r i).depth ≤ h :=
  ⟨Finset.univ.sup fun i => (r i).depth,
    fun i => Finset.le_sup (f:=fun i => (r i).depth) (Finset.mem_univ i)⟩

end
end FastLDMI.Saved
