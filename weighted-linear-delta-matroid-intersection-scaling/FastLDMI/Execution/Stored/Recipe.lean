import FastLDMI.CellAudit
import FastLDMI.Execution.Roster.Detail

/-! # A finite description of a cached cell, including both delayed operations -/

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

/-- The records contain data for one leaf or one composite, with the
previous cells indexed by the finite vertex set. No function on vector
arguments, heavy solver, result or running time is a field. -/
inductive Recipe (V W K : Type) : Type 1
  | leaf (axis : Axis V) (q : V → ℤ) (h : V)
  | node (axis : Axis V) (aux : Axis W) (p : Slate.Plan V W K)
      (sides : List (W → K)) (children : V → Recipe V W K)

/-- Denotation of the finite description. Used for reasoning about a
resident cell. Evaluation does not rebuild its past on every lookup. -/
def Recipe.item (σ : Slate.Solver K) : Recipe V W K → Slate.Item V W K
  | .leaf v q h => ⟨(newborn K v q h).val,none⟩
  | .node v ω p D u =>
    Slate.save (Clay.accept (Slate.fin p.n) v ω (σ p.n) p.sheet D
      (fun i => ((u i).item σ).cell)).val

theorem Recipe.origin (σ : Slate.Solver K) (e : Recipe V W K) :
    Born σ (e.item σ) := by
  induction e with
  | leaf v q h => exact .leaf v q h
  | node v ω p D u ih => exact .node v ω p D (fun i => (u i).item σ) ih

end
end FastLDMI.Saved
