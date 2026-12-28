import GMP.Time.Search.Handle
import GMP.Structures.Generate

/-!
# Four evaluations with a common read-only environment

There is no vector operation. Each input is projected from the
fixed-length tuple and the environment is threaded through all
four invocations in order.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Structures.Generation

variable {E : Type}

abbrev ProbeAt (E : Type) := Generator E ℕ

def fourPass (f : ProbeAt E) (x : E × Four) : Run (E × Four) :=
  Cost.bind (Cost.frame f (x.2,x.1,x.2.1)) fun a =>
  Cost.bind (Cost.frame f ((a.1,a.2.2),a.2.1,a.1.2.1)) fun b =>
  Cost.bind (Cost.frame f ((b.1,b.2.2),b.2.1,b.1.1.2.2.1)) fun c =>
  Cost.bind (Cost.frame f ((c.1,c.2.2),c.2.1,c.1.1.1.2.2.2)) fun d =>
  ret (d.2.1,d.1.1.1.2,d.1.1.2,d.1.2,d.2.2)

theorem fourPass_checked {f : ProbeAt E} (h : Checked Bit f) :
    Checked Bit (fourPass f) := by
  unfold fourPass
  certify_cost [h]

theorem fourPass_spec {f : ProbeAt E} {e : E} {y : Four} {g : ℕ → ℕ} {C : ℕ}
    (h : ∀ j, listed y j → (f (e,j)).1 = (e,g j) ∧ (f (e,j)).2 ≤ C) :
    (fourPass f (e,y)).1 = (e,mapFour g y) ∧ (fourPass f (e,y)).2 ≤ 4*C+4 := by
  obtain ⟨a,aa⟩ := h _ (.inl rfl)
  obtain ⟨b,bb⟩ := h _ (.inr (.inl rfl))
  obtain ⟨c,cc⟩ := h _ (.inr (.inr (.inl rfl)))
  obtain ⟨d,dd⟩ := h _ (.inr (.inr (.inr rfl)))
  simp only [fourPass,Cost.frame,Cost.bind,ret,mapFour,a,b,c,d]
  exact ⟨trivial,by omega⟩

abbrev Site := Store × ℕ × ℕ

def unpackSlot (v : Site × ℕ) : Run (Site × ℕ) :=
  Cost.branch (Cost.eq v.2 0) (fun _ => ret (v.1,0)) fun _ =>
  Cost.bind (Cost.sub v.2 1) fun j =>
  Cost.bind (Cost.frame Stride.walk (v.1.2,((v.1.1,0),v.1.2.1),v.1.2.2,j)) fun r =>
  ret ((r.2.1,r.1),r.2.2.1)

def unpackToken (v : Site × ℕ) : Run (Site × ℕ) :=
  Cost.bind (Cost.div v.2 2) fun j => unpackSlot (v.1,j)

def openSlots := fourPass unpackToken

theorem unpackSlot_checked : Checked Bit unpackSlot := by
  unfold unpackSlot
  certify_cost [Stride.walk_checked]

theorem unpackToken_checked : Checked Bit unpackToken := by certify_cost [unpackSlot_checked]
theorem openSlots_checked : Checked Bit openSlots := fourPass_checked unpackToken_checked

theorem unpackSlot_spec (s : Store) (i d j : ℕ) :
    let z := unpackSlot ((s,d,i),j)
    z.1 = ((s,d,i),childAt s d i j) ∧ z.2 ≤ 7+28*d := by
  by_cases zero : j = 0
  · simp [unpackSlot,childAt,branch,Cost.eq,ret,zero]
    omega
  obtain ⟨first,price⟩ := Stride.walk_spec s 0 d i (j-1)
  simp only [unpackSlot,Cost.bind,branch,Cost.eq,decide_eq_true_eq,zero,ite_false,
    Cost.sub,Cost.frame,ret,first,Stride.destination,ite_true,childAt]
  exact ⟨trivial,by omega⟩

theorem openSlots_spec (s : Store) (i d : ℕ) (y : Four) :
    let z := openSlots ((s,d,i),y)
    z.1 = ((s,d,i),cuts s d i y) ∧ z.2 ≤ 40+112*d := by
  have steps (a : ℕ) (_ : listed y a) :
      (unpackToken ((s,d,i),a)).1 = ((s,d,i),childAt s d i (a/2)) ∧
      (unpackToken ((s,d,i),a)).2 ≤ 9+28*d := by
    obtain ⟨first,price⟩ := unpackSlot_spec s i d (a/2)
    simp only [unpackToken,Cost.bind,Cost.div,first]
    exact ⟨trivial,by omega⟩
  obtain ⟨first,price⟩ := fourPass_spec (g := fun a => childAt s d i (a/2)) steps
  exact ⟨first,price.trans (by omega)⟩

end GMP.Search.Geometry

