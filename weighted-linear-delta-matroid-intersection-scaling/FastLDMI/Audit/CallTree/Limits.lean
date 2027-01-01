import FastLDMI.Audit.CallTree.Plan

/-! # Counting and identifying task invocations in the action syntax -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


abbrev Menu := {U T : Type} → Scaling.Task U T → Prop

def Piece.invocations : Piece → ℕ
  | .task _ _ _ => 1
  | _ => 0

def Piece.named (a : Menu) : Piece → Prop
  | .task p _ _ => a p
  | _ => True

def uses (l : List Piece) := (l.map Piece.invocations).sum

structure Within (a : Menu) (k : ℕ) (l : List Piece) : Prop where
  calls : ∀ e ∈ l, Piece.named a e
  count : uses l ≤ k

namespace Within
variable {a : Menu} {k u : ℕ} {l j : List Piece}

theorem weaken (h : Within a k l) (e : k ≤ u) : Within a u l :=
  ⟨h.calls,h.count.trans e⟩

theorem append (p : Within a k l) (q : Within a u j) : Within a (k+u) (l ++ j) := by
  constructor
  · intro e s
    rcases List.mem_append.mp s with s | s
    · exact p.calls _ s
    · exact q.calls _ s
  · rw [uses,List.map_append,List.sum_append]
    exact Nat.add_le_add p.count q.count

theorem empty (a : Menu) : Within a 0 [] :=
  ⟨fun _ s => False.elim (List.not_mem_nil s),Nat.le_refl _⟩

theorem step (a : Menu) (e : Steps.Event) : Within a 0 [.step e] := by
  refine ⟨?_,Nat.le_refl _⟩
  intro x h
  obtain rfl := List.mem_singleton.mp h
  exact trivial

theorem scalar (a : Menu) (p : Pulse B) : Within a 0 [.calc p] := by
  refine ⟨?_,Nat.le_refl _⟩
  intro x h
  obtain rfl := List.mem_singleton.mp h
  exact trivial

theorem paid {q : Scaling.Task A B} (ok : a q) {x : A} (e : Paid q x) :
    Within a 1 [.task q x e] := by
  refine ⟨?_,Nat.le_refl _⟩
  intro y h
  obtain rfl := List.mem_singleton.mp h
  exact ok

theorem steps (a : Menu) (l : List Steps.Event) : Within a 0 (l.map Piece.step) := by
  induction l with
  | nil => exact empty _
  | cons e _ ih => exact (step a e).append ih

end Within

namespace Plan

/-- A structural rule for concatenation and an alternative rule for
conditionals. Only the selected branch contributes calls. -/
def permits {A : Type} {r : Action A} (m : Plan r) (a : Menu) : ℕ → Prop :=
  match m with
  | .calc _ | .number _ _ => fun _ => True
  | .invoke op _ => fun k => a op ∧ 1 ≤ k
  | .chain p q => fun k => ∃ i j, i + j ≤ k ∧ p.permits a i ∧ ∀ x, (q x).permits a j
  | .branch _ p q => fun k => p.permits a k ∧ q.permits a k
  | .decode _ p => fun k => ∀ x, (p x).permits a k

end Plan

end
end FastLDMI.CallTree
