import FastLDMI.Audit.CallTree.PlanUnique

/-! # Concatenating action executions at paid subcall boundaries -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


/-- An instruction or a concrete compiled action. The latter has a
receipt, so the action and its replay cannot be chosen independently. -/
inductive Fragment where
  | unit (e : Piece)
  | effect {T : Type} {r : Action T} (p : Plan r) (y : T) (t : ℕ) (e : r y t)

namespace Fragment

def cost : Fragment → ℕ
  | .unit e => e.ticks
  | .effect _ _ t _ => t

def safe : Fragment → Prop
  | .unit _ => True
  | .effect p _ _ _ => p.Stable

/-- Replaying a fragment contains no test of an alleged duration. -/
def proceeds : Fragment → List Piece → Prop
  | .unit e => fun l => l = [e]
  | .effect p y _ _ => p.performs y

theorem complete (f : Fragment) : ∃ l, f.proceeds l ∧ duration l = f.cost := by
  cases f with
  | unit e => exact ⟨[e],rfl,rfl⟩
  | effect p _ _ e => exact p.expand e

theorem unique {f : Fragment} (d : f.safe) {l i} (a : f.proceeds l) (b : f.proceeds i) :
    l = i := by
  cases f with
  | unit =>
    rw [proceeds] at a b
    exact a.trans b.symm
  | effect p => exact (p.unique d a b).2

end Fragment

inductive Sequence : List Fragment → List Piece → Prop
  | nil : Sequence [] []
  | cons {f i l j} (head : Fragment.proceeds f i) (tail : Sequence l j) :
      Sequence (f::l) (i ++ j)

def sumCost (l : List Fragment) := (l.map Fragment.cost).sum

theorem Sequence.expand (l : List Fragment) : ∃ i, Sequence l i ∧ duration i = sumCost l := by
  induction l with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons f l ih =>
    obtain ⟨a,g,u⟩ := f.complete
    obtain ⟨b,h,v⟩ := ih
    exact ⟨a ++ b,.cons g h,by rw [duration_append,u,v];rfl⟩

theorem Sequence.unique {l : List Fragment} {i j : List Piece}
    (d : ∀ f ∈ l, Fragment.safe f) (a : Sequence l i) (b : Sequence l j) : i = j := by
  induction a generalizing j with
  | nil => cases b; rfl
  | cons e _ ih =>
    cases b with
    | cons u h =>
      obtain rfl := Fragment.unique (d _ List.mem_cons_self) e u
      obtain rfl := ih (fun f m => d f (List.mem_cons_of_mem _ m)) h
      rfl

end
end FastLDMI.CallTree
