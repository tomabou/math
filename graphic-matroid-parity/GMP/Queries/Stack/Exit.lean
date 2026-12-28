import GMP.Queries.Stack.Layer

/-!
# Closing the parent after the child retires
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Guide Active)
open Keys (Bit)

variable {A S Z Y : Type} {a d : ℕ} {E : Bridge.Config}
  {t : Anchor.Test a d A Y} {rate : ℕ → ℕ}

def leave (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y) :
    Stack.Move (Cell (Item A) (Layer a d A S)) Z :=
  fun s =>
  let r := frame (Anchor.retire blank a d t) (((split s.1.2).2,s.2),s.1.1,(split s.1.2).1)
  (((r.1.2.1,link (r.1.2.2,r.1.1.1)),r.1.1.2),r.2)

theorem leave_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate) (blank : A) :
    Checked Bit (leave (S := S) (Z := Z) blank a d t) := by
  unfold leave split link
  certify_cost [Anchor.retire_checked sc w blank]

theorem leave_spec (w : Works (viewTest t) rate) (pos : 0 < E.F) (blank : A)
    (g : Guide A d) (b u : ℕ) (r : S → Prop) (z : Z) (P : Item A → Prop) :
    Transition (leave blank a d t) E.M z z P
      (Pool.Buffered E.M (Active E t g b u (Pool.Buffered (E.capacity a) (idle r))))
      (Pool.Buffered E.M (idle (dormant E t r)))
      ⟨1,Bridge.closeRate a (rate E.h)⟩ := by
  rintro ⟨s,D⟩ x k ⟨pool,act⟩ l _
  obtain ⟨h,child⟩ := paused.mp act
  obtain ⟨back,off,tm⟩ := h.retire l pool w pos blank
  simp only [leave,frame,back]
  exact ⟨True.intro,0,⟨pool,off,child⟩,(Nat.add_zero _).le.trans (tm.trans (Nat.le_add_right _ _))⟩

end GMP.Queries.Stack
