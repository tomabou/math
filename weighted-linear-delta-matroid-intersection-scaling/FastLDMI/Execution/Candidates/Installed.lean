import FastLDMI.Execution.Candidates.First
import FastLDMI.TS2.Loom.Scope
import FastLDMI.TS2.Loom.Emit
import FastLDMI.TS2.Planner.Leaf

/-! # The three guards that use the length immediately after a copy -/

open LDMI
namespace FastLDMI.Candidates
open MM (Result)
noncomputable section

variable {A K : Type} {n k : ℕ}
set_option synthInstance.maxSize 2100
set_option maxRecDepth 3200
set_option maxHeartbeats 260000

open Pulse TS2
variable {V : Type} [Fintype V] [DecidableEq V] {a : ℕ}

theorem scope (v : Ambient.Layout V) (γ : V → Fin a) (x : Arbor.Bed V K)
    (h j : V) (g : List V) (old : ℕ → Option V) :
    first g old (fun _ => ref none) (Loom.route v γ x h j) =
      project (Loom.scope v γ x h j g) := by
  rw [first_eq]
  rfl

theorem emit (mark : Fin n → Fin a) (hub : Fin n → Fin n)
    (b k : Fin n) (l : List (Fin n)) (old : ℕ → Option (Fin n)) :
    first l old (fun _ => ref none) (Loom.write mark hub b k) =
      project (Loom.emit mark hub b k l) := by
  rw [first_eq]
  rfl

theorem items (v : Ambient.Layout V) (γ : V → Fin a) (h : V)
    (g : List V) (Q : Moves.Queue a K) (old : ℕ → Option V) :
    first g old (fun _ => ref Q) (fun e j => Planner.fresh v γ h e j Q) =
      project (Planner.items v γ h g Q) := by
  rw [first_eq]
  rfl

end
end FastLDMI.Candidates
