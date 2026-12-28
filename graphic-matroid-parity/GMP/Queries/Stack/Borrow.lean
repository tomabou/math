import GMP.Queries.Anchor
import GMP.Queries.Stack.Status

/-!
# Passing the environment to a nested device

These are reassociations of uniquely owned components. In
particular the child never receives a copy of a history array.
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Node Guide Active)
open Keys (Bit)

variable {A S Z Y : Type} {a d k b u c : ℕ} {E : Bridge.Config}
  {t : Anchor.Test a d A Y} {rate : ℕ → ℕ}
  {R : Cache (Item A) S} {g : Guide A d} {s : Node a d A S × Z}
  {x : Multiset (Row (Item A))} {z : Z} {p : Action (Item A) S Z}

def push (s : Node a d A S × Z) : Node a d A (S × Z) :=
  (s.1.1,s.1.2.1,s.1.2.2.1,s.1.2.2.2,s.2)

def pop (s : Node a d A (S × Z)) : Node a d A S × Z :=
  ((s.1,s.2.1,s.2.2.1,s.2.2.2.1),s.2.2.2.2)

theorem push_iff :
    Active E t g b u (held z R) (push s) x k ↔ held z (Active E t g b u R) s x k := by
  constructor
  · rintro ⟨e,f,r,V,j,m,ok,sub,cv,⟨v,h,i,l,eq,hld,w⟩,v₀⟩
    obtain ⟨P,vis,back,child⟩ := hld.expose
    exact ⟨back,e,f,r,V,j,m,ok,sub,cv,⟨v,h,i,l,eq,vis.attach child,w⟩,v₀⟩
  · rintro ⟨back,e,f,r,V,j,m,ok,sub,cv,⟨v,h,i,l,eq,hld,w⟩,v₀⟩
    obtain ⟨P,vis,child⟩ := hld.expose
    exact ⟨e,f,r,V,j,m,ok,sub,cv,⟨v,h,i,l,eq,
      vis.attach (R' := held z R) (w := (s.1.2.2.2,s.2)) ⟨back,child⟩,w⟩,v₀⟩

theorem pop_iff {v : Node a d A (S × Z)} :
    held z (Active E t g b u R) (pop v) x k ↔ Active E t g b u (held z R) v x k :=
  (push_iff (s := pop v)).symm

def drive (blank : A) (a d : ℕ) (t : Anchor.Test a d A Y) (p : Action (Item A) S Z) :
    Action (Item A) (Node a d A S) Z :=
  fun y =>
    let w := Anchor.update blank a d t p (push y.1,y.2)
    (pop w.1,w.2)

theorem drive_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate) (blank : A)
    (hp : Checked Bit p) : Checked Bit (drive blank a d t p) := by
  unfold drive push pop
  certify_cost [Anchor.update_checked sc w blank hp]

theorem drive_spec (w : Works (viewTest t) rate) (pos : 0 < E.F) (blank : A)
    (h : Funded p (Legal (E.capacity a)) (held z R) c) (g : Guide A d) (b u : ℕ) :
    Funded (drive blank a d t p) (Legal E.M) (held z (Active E t g b u R))
      (Bridge.debit a (rate E.h) c u) := by
  refine ⟨fun l k => k.shrink l,?_⟩
  intro s x y cmd k start l m op
  obtain ⟨j,active,tm⟩ := (Anchor.update_spec w pos blank h g b u).change
    (push_iff.mpr start) l m op
  exact ⟨j,pop_iff.mpr active,tm⟩

end GMP.Queries.Stack
