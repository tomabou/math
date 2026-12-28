import GMP.Queries.Stack.Layer

/-!
# One-time storage at a depth

The auxiliary header routine calculates the fanout, vertex
capacity and width on the current input. The pool size for the
next layer is calculated from the current pool size.
-/

namespace GMP.Queries.Stack

open GMP.Cost Keys.Index Net
open Anchor (Item)
open Keys (Bit)

abbrev Header (Z : Type) := Z → Run (Z × ℕ × ℕ × ℕ)

variable {A S Z Y I : Type} {a d m j : ℕ} {z : Z} {r : S → Prop}
  {E : Bridge.Config} {t : Anchor.Test a d A Y} {rate : ℕ → ℕ}
  {child : Device (Item A) S Z I} {header : Header Z}

def prepare (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y)
    (header : Header Z) (child : Device (Item A) S Z I) (s : ℕ × Z) :
    Run (Layer a d A S × Z) :=
  Cost.bind (frame header s) fun w =>
  Cost.bind (Bridge.room a w.1) fun m =>
  Cost.bind (frame child.reserve ((w.1,w.2.2),m,w.2.1)) fun q =>
  let b := frame (Anchor.reserve blank a d t) (q.2,q.1)
  ((link (b.1.2,b.1.1.1),b.1.1.2),b.2)

theorem prepare_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (u : Checked Bit header) (h : CheckedDevice child) (blank : A) :
    Checked Bit (prepare blank a d t header child) := by
  have room : Checked Bit (Bridge.room a) := by certify_cost
  change Checked Bit (prepare blank a d t header child)
  unfold prepare link
  certify_cost [h.reserve,Anchor.reserve_checked sc w blank]

structure Sized (header : Header Z) (z : Z) (E : Bridge.Config) (c : ℕ) : Prop where
  fields : (header z).1 = (z,E.F,E.N,E.h)
  cost : (header z).2 ≤ c

def initial (E : Bridge.Config) (a m j r : ℕ) :=
  m+7+j+(Bridge.prepCost E a r+10)+3

theorem prepare_spec (w : Works (viewTest t) rate) (hdr : Sized header z E m)
    (boot : Prepared child.reserve (E.capacity a) z r j) (blank : A) :
    Prepared (prepare blank a d t header child) E.M z (dormant E t r)
      (initial E a m j (rate E.h)) := by
  obtain ⟨back,childOK,time⟩ := boot
  obtain ⟨here,elapsed⟩ := Anchor.reserve_spec w blank E
  have cost := hdr.cost
  have read : (Bridge.room a E.M).2 = 7 := rfl
  simp only [Prepared,prepare,Cost.bind,frame,hdr.fields,Bridge.room_spec E a]
  refine ⟨back,⟨here,childOK⟩,?_⟩
  unfold Bridge.Config.sizes at elapsed
  unfold initial
  omega

end GMP.Queries.Stack
