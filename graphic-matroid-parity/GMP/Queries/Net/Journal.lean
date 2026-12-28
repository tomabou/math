import GMP.Queries.Digit.System
import GMP.Queries.Keys.Expansion

/-!
# Representative journals

A journal is a sequence of actual changes of the representative
multiset, with multiplicities. A command can be replayed on a
different data structure. Appending records neither a whole set nor
a copy of the old registry.
-/

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic

abbrev Log (X : Type) := Array (Command X)
abbrev Track (A : Type) := Registry A × Log (Row A)

inductive Replay {A : Type} (L : Multiset A → Prop) : Multiset A → List (Command A) → Multiset A → Prop
  | nil (u : Multiset A) : Replay L u [] u
  | snoc {u v w : Multiset A} {l : List (Command A)} {x : Command A}
      (prev : Replay L u l v) (step : Toggle x v w) (old : L v) (new : L w) : Replay L u (l++[x]) w

variable {A K R : Type}

def track (b : A) (n : ℕ) : Run (Track A) :=
  Cost.bind (initial b n) fun t =>
  Cost.bind (newArray (Y := Command (Row A)) ()) fun l =>
  ret (t,l)

def mark : Action A (Track A) :=
  fun z =>
  Cost.bind (frame record ((z.1.2,z.2),z.1.1,z.2)) fun v =>
  frame appendCell (v.2,v.1)

section
variable [Field K] [DecidableEq K]

theorem track_checked (a : Scalar K A) (b : A) : Checked K (track b) := by
  have cell : Cell K (Command (Row A)) := .scalar (.pair .bit (row_scalar a))
  have su : Scalar K Unit := .unit
  change Checked K (track b)
  certify_cost [initial_checked a b,Checked.newArray cell]

theorem mark_checked (a : Scalar K A) : Checked K (mark (A := A)) := by
  have cell : Cell K (Command (Row A)) := .scalar (.pair .bit (row_scalar a))
  change Checked K (mark (A := A))
  certify_cost [record_checked a,Checked.appendCell cell]

end

def Journal (M : ℕ) (u : Multiset (Row A)) : Relation A (Track A) :=
  fun s t => Index M s.1 t ∧ Replay (Keys.Index.Legal M) u s.2.toList t

theorem track_spec (M : ℕ) (b : A) :
    Journal M 0 (track b M).1 0 ∧ (track b M).2 = 6+3*M :=
  ⟨⟨initial_index M b,.nil _⟩,by simp only [track,initial,Cost.bind,alloc,ret,newArray]; omega⟩

theorem mark_spec (M F j N : ℕ) (f : A → List R) (u : Multiset (Row A)) :
    Supports mark (Legal M F j N f) (Journal M u) 6 := by
  refine ⟨fun e a => a.shrink e,?_⟩
  intro s x y c a l r e
  have p := record_spec.change a.1 l r e
  refine ⟨⟨p.1,?_⟩,le_rfl⟩
  change Replay (Keys.Index.Legal M) u (s.2.push c).toList y
  rw [Array.toList_push]
  exact a.2.snoc e ⟨l.distinct,fun x hx => (l.good _ hx).1⟩
    ⟨r.distinct,fun x hx => (r.good _ hx).1⟩

end GMP.Queries.Net
