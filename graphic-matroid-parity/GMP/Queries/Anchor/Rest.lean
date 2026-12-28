import GMP.Queries.Anchor.Wake

/-!
# Creating and retiring an interval

Only an empty graph and an unused board are required while closed.
A board may retain the two old sorted directories until overwritten.
-/

namespace GMP.Queries.Anchor

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Keys (Bit)
open Ordered (Table)

variable {A Y : Type} {a d b k u : ℕ} {E : Bridge.Config} {t : Test a d A Y}
  {g : Guide A d} {s : Local a d A} {v : Pool.Data (Item A)}
  {x : Multiset (Row (Item A))} {rate : ℕ → ℕ}

def unused (h : ℕ) : Run Table :=
  Cost.bind (frame (fun _ : ℕ => Cost.alloc 0 ((0,0) : Ordered.Pair)) (h,h)) fun v =>
  Cost.bind (frame (fun _ : ℕ => Cost.alloc 0 (0 : ℕ)) (v,v.1)) fun s =>
  ret (((0,s.1.1),s.1.2),s.2)

def reserve (z : A) (a d : ℕ) (t : Test a d A Y) (s : Bridge.Sizes) :
    Run (Local a d A) :=
  Cost.bind (frame unused (s,s.2.2.2)) fun x =>
  Cost.bind (frame unused (x,x.1.2.2.2)) fun y =>
  frame (Bridge.prepare a t (defaultRow z d)) (((0,0,0),y.1.2,y.2),y.1.1)

theorem unused_checked : Checked Bit unused := by certify_cost

theorem reserve_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (z : A) : Checked Bit (reserve z a d t) := by
  certify_cost [unused_checked,
    Bridge.prepare_checked (.pair .index sc) (tuple (d+1)) w (defaultRow z d)]

theorem reserve_spec (w : Works (viewTest t) rate) (z : A) (E : Bridge.Config) :
    let r := reserve z a d t E.sizes
    Idle E t r.1 ∧ r.2 ≤ Bridge.prepCost E a (rate E.h)+10 := by
  obtain ⟨e,time⟩ := Bridge.prepare_spec w (defaultRow z d) E
  refine ⟨e,?_⟩
  simp only [reserve,Cost.bind,frame,unused,Cost.alloc,ret]
  omega

def retire (z : A) (a d : ℕ) (t : Test a d A Y) (s : Pool.Data (Item A) × Local a d A) :
    Run (Pool.Data (Item A) × Local a d A) :=
  let x := frame (Bridge.close a t (defaultRow z d)) (s.2.1,s.1,s.2.2)
  ((x.1.2.1,x.1.1,x.1.2.2),x.2)

theorem retire_checked (sc : Scalar Bit A) (w : Works (viewTest t) rate)
    (z : A) : Checked Bit (retire z a d t) := by
  certify_cost [Bridge.close_checked (.pair .index sc) (tuple (d+1)) w (defaultRow z d)]

theorem Active.retire (h : Active E t g b u (free (Pool.Valid (E.capacity a))) s x k)
    (l : Legal E.M x) (pool : Pool.Valid E.M v x) (w : Works (viewTest t) rate)
    (pos : 0 < E.F) (z : A) :
    let r := Anchor.retire z a d t (v,s)
    r.1.1 = v ∧ Idle E t r.1.2 ∧ r.2 ≤ 1+x.card*Bridge.closeRate a (rate E.h) := by
  obtain ⟨_,_,_,_,_,m,_,sub,_,act,_⟩ := h
  exact Bridge.close_spec w pos (defaultRow z d) (m.fit.shrink sub) act l pool

end GMP.Queries.Anchor
