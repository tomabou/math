import GMP.Time.Search.DeskCreate

/-!
# Appending a local record and maintaining the external name map
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

namespace Library

variable {X : Type} (p : Library X)

abbrev Registration (X : Type) := Shelf X × ℕ × ℕ × Sample

def enter (z : Registration X) : Run (Shelf X) :=
  let s := z.1.2
  let e := z.2.2.2
  let r := (z.2.2.1,e.2.2.1,e.2.2.2)
  Cost.bind (Cost.size s.1.2) fun i =>
  Cost.bind (Cost.frame p.service.add
    ((s.1.2,s.2,r),(z.1.1,s.1.1),z.2.1,i,e)) fun w =>
  Cost.bind (Cost.frame Cost.appendCell
    ((w.1.2.1,w.1.2.2,w.2),w.1.1,w.1.2.2)) fun a =>
  Cost.bind (Cost.frame Cost.appendCell
    ((a.1.1.2,a.1.2.2,a.2),a.1.1.1,a.1.2.1.2.2)) fun v =>
  ret (v.1.2.1.1,(v.1.2.1.2,v.1.2.2),v.2,v.1.1)

def enteredNode (w : Node X) (x : X) (id : ℕ) (e : Sample) : Node X :=
  ((x,w.1.2.push (id,key e,level e)),w.2.1.push (level e),w.2.2)

theorem append_slot : Checked Bit (Cost.appendCell (Y:=Slot)) := .appendCell (.scalar slot_scalar)
theorem enter_checked : Checked Bit p.enter := by
  unfold enter
  certify_cost [p.service.checkedAdd,append_slot,push_checked]

variable {p} {s : Shelf X} {k n h id : ℕ} {z : Entries Sample} {f : Names}
    {x : X} {e : Sample}

theorem enter_eq {d : ℕ} (g : p.Valid k n z f s)
    (v : p.service.add ((s.1,s.2.1.1),h,n,e) = ((s.1,x),d)) :
    p.enter (s,h,id,e) = ((s.1,enteredNode s.2 x id e),d+13) := by
  simp only [enter,Cost.bind,Cost.size,g.size,Cost.frame,v,Cost.appendCell,ret,
    enteredNode,Mini.key,Mini.level]
  congr 1
  omega

theorem Valid.enter (g : p.Valid k n z f s)
    (v : p.service.ok k (n+1) (entered z n e) x) (id : ℕ) :
    p.Valid k (n+1) (entered z n e) (Mini.append f n id)
      (s.1,enteredNode s.2 x id e) := by
  refine ⟨g.table,v,(Array.size_push ..).trans (congrArg (·+1) g.size),
    (Array.size_push ..).trans (congrArg (·+1) g.count),?_,?_⟩
  · intro i hi
    simp only [enteredNode,Array.getElem?_push,g.size,Mini.append,entered]
    by_cases d : i = n
    · simp only [ite_eq_left d]
    simp only [ite_eq_right d]
    exact g.slot _ (by omega)
  intro i hi
  simp only [enteredNode,Array.getElem?_push,g.count,entered]
  by_cases d : i = n
  · simp only [ite_eq_left d]
  simp only [ite_eq_right d]
  exact g.levels _ (by omega)

theorem enter_spec (g : p.Valid k n z f s) (depth : k ≤ 2^h) (space : n+1 < k)
    (w : Allowed k e) (id : ℕ) :
    ∃ b d, p.enter (s,h,id,e) = ((s.1,b),d) ∧
      p.Valid k (n+1) (entered z n e) (Mini.append f n id) (s.1,b) ∧
      b.2.2 = s.2.2.2 ∧ d ≤ p.service.price*(h+1)+13 := by
  obtain ⟨y,j,r,q,a⟩ := p.service.step g.table g.records depth space w
  exact ⟨_,_,enter_eq g r,g.enter q _,rfl,Nat.add_le_add_right a _⟩

end Library

end GMP.Search.Desk

