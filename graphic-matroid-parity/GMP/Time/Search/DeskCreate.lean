import GMP.Time.Search.DeskLibrary

/-!
# Allocation and scalar inspection of a small graph
-/

namespace GMP.Search.Desk

open GMP.Cost GMP.Queries.Digit Mini Mini.Local Orbit

namespace Library

variable {X : Type} (p : Library X)

def seed (t : Kit) : Run (Kit × X) := Cost.frame p.service.fresh (t,())

def create (t : Kit) : Run (Shelf X) :=
  Cost.bind (p.seed t) fun a =>
  Cost.bind (Cost.extend a 0 (0,0,0)) fun u =>
  Cost.bind (Cost.extend u 0 0) fun v =>
  Cost.bind (empty v.1.1.1) fun d =>
  ret (v.1.1.1,(v.1.1.2,v.1.2),v.2,(d,d),0)

def newNode (t : Kit) : Node X :=
  (((p.service.fresh ()).1,#[]),#[],((empty t).1,(empty t).1),0)

theorem seed_checked : Checked Bit p.seed :=
  .input (p:=fun t : Kit => (t,())) (q:=Cost.frame p.service.fresh) (.save .unit (.lit .unit ())) (.frame p.service.checkedFresh)

theorem create_checked : Checked Bit p.create := by
  unfold create
  certify_cost [p.seed_checked,empty_expr]

theorem create_eq (t : Kit) : p.create t =
    ((t,p.newNode t),(p.service.fresh ()).2+13) := by
  simp only [create,newNode,seed,Cost.bind,Cost.frame,Cost.extend,Cost.alloc,
    Array.replicate_zero,empty_cost,ret]

theorem create_spec {t : Kit} {k : ℕ} (g : Kit.Valid k t) (w : 0 < k)
    (z : Entries Sample) (name : Names) :
    (p.create t).1 = (t,p.newNode t) ∧ p.Valid k 0 z name (t,p.newNode t) ∧
      (p.create t).2 ≤ p.service.price+13 := by
  obtain ⟨a,b⟩ := p.service.init w z
  rw [p.create_eq]
  exact ⟨rfl,⟨g,a,rfl,rfl,by simp,by simp⟩,Nat.add_le_add_right b 13⟩

def readSlot (z : Node X × ℕ) := Cost.read z.1.1.2 z.2 (0,0,0)

theorem readSlot_expr : Expr Bit (readSlot (X:=X)) := by certify_cost

theorem Valid.readSlot {p : Library X} {k n : ℕ} {z : Entries Sample}
    {f : Names} {s : Shelf X} (g : p.Valid k n z f s) {i : ℕ} (h : i < n) :
    Library.readSlot (s.2,i) = ((f i,key (z i),level (z i)),1) := by
  simp only [Library.readSlot,Cost.read,g.slot _ h,Option.getD_some]

end Library

end GMP.Search.Desk

