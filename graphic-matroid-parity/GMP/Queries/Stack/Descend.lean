import GMP.Queries.Stack.Borrow

/-!
# Accounting for a child transition inside an open layer
-/

namespace GMP.Queries.Stack

open GMP.Cost GMP.Structures.Mutations Keys.Index Net
open Anchor (Item Node Guide Active)
open Keys (Bit)

variable {A S Z Y : Type} {a d k b u v : ℕ} {E : Bridge.Config}
  {t : Anchor.Test a d A Y} {rate : ℕ → ℕ}
  {R Q : Cache (Item A) S} {g : Guide A d} {s : Node a d A S}
  {x : Multiset (Row (Item A))} {z z' : Z} {p : Stack.Move S Z}
  {P : Item A → Prop} {f : Fee}

theorem diminish (h : Active E t g b u R s x k) (le : v ≤ u) :
    ∃ i ≤ k, Active E t g b v R s x i := by
  obtain ⟨e,t₀,r,V,j,m,ok,sub,cv,⟨W,B,i,l,eq,hld,rfl⟩,rfl⟩ := h
  exact ⟨_,Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _,
    e,t₀,r,V,_,m,ok,sub,cv,⟨W,B,i,l,eq,hld,rfl⟩,rfl⟩

def descend (A : Type) (a d : ℕ) (p : Stack.Move S Z) : Stack.Move (Node a d A S) Z :=
  fun s =>
    let w := Anchor.pass p (push s)
    (pop w.1,w.2)

theorem descend_checked (A : Type) (a d : ℕ) (hp : Checked Bit p) :
    Checked Bit (descend A a d p) := by
  unfold descend push pop
  certify_cost [Anchor.pass_checked (a := a) (d := d) (A := A) hp]

def Fee.through (f : Fee) (N : ℕ) : Fee := ⟨f.eval N,0⟩

theorem descend_spec (w : Works (viewTest t) rate) (pos : 0 < E.F)
    (h : Transition p (E.capacity a) z z' P R Q f)
    (le : v+f.each ≤ u) (g : Guide A d) (b : ℕ) :
    Transition (descend A a d p) E.M z z' P (Active E t g b u R) (Active E t g b v Q)
      (f.through (E.limit a)) := by
  intro s x k start l live
  obtain ⟨j,jk,y⟩ := diminish start le
  have a₀ : Active E t g b (v+f.each) (held z R) (push (s,z)) x j := push_iff.mpr ⟨rfl,y⟩
  obtain ⟨i,out,tm⟩ := a₀.pass (f := p) (Q := held z' Q) (base := f.fixed)
    l w pos (by
      rintro t k ⟨_,a⟩ legal sub
      obtain ⟨back,i,state,tm⟩ := h _ _ _ a legal (fun u m => live u (sub u m))
      exact ⟨i,⟨back,state⟩,tm⟩)
  obtain ⟨back,active⟩ := pop_iff.mpr out
  refine ⟨back,i,active,?_⟩
  simp only [Fee.through,Fee.eval,Nat.mul_zero,Nat.add_zero]
  exact tm.trans (Nat.add_le_add_left jk _)

end GMP.Queries.Stack
