import GMP.Queries.Stack.Base

/-!
# Replacing the suffix at an interval boundary

The environment is advanced once at the root of the retiring suffix.
The same prefix pool is used to unload the old records and enumerate
the new ones.
-/

namespace GMP.Queries.Stack

open GMP.Cost Keys.Index
open Keys (Bit)

variable {X S Z : Type} {M c k : ℕ} {z z' : Z} {P : X → Prop}
  {R Q U : Cache X S} {p q : Move S Z} {f g : Fee} {shift : Z → Run Z}

def renew (retire : Move S Z) (shift : Z → Run Z) (wake : Move S Z) : Move S Z :=
  fun s =>
  Cost.bind (retire s) fun r =>
  Cost.bind (frame shift r) wake

theorem renew_checked (r : Checked Bit p) (v : Checked Bit shift) (w : Checked Bit q) :
    Checked Bit (renew p shift q) := by certify_cost

def replacement (f g : Fee) (c : ℕ) : Fee := ⟨f.fixed+g.fixed+c+2,f.each+g.each⟩

theorem Transition.renew (r : Transition p M z z P R U f)
    (v : (shift z).1 = z') (t : (shift z).2 ≤ c) (w : Transition q M z' z' P U Q g) :
    Transition (Stack.renew p shift q) M z z' P R Q (replacement f g c) := by
  intro s x k start ok live
  obtain ⟨e,i,u,h⟩ := r s x k start ok live
  obtain ⟨e',j,fresh,t'⟩ := w _ _ _ u ok live
  simp only [Stack.renew,Cost.bind,frame,e,v]
  refine ⟨e',j,fresh,?_⟩
  unfold Fee.eval at *
  simp only [replacement,Nat.mul_add]
  omega

abbrev Selector (Z : Type) := Z → Run (Z × Bool)

def switch (test : Selector Z) (yes no : Move S Z) : Move S Z :=
  fun s =>
  Cost.bind (frame test s) fun w =>
  branch (ret w.2.2) (fun _ => yes (w.1,w.2.1)) (fun _ => no (w.1,w.2.1))

variable {test : Selector Z} {b : Bool}

theorem switch_checked (a : Checked Bit test) (r : Checked Bit p) (w : Checked Bit q) :
    Checked Bit (switch test p q) := by certify_cost

def Fee.plus (f : Fee) (c : ℕ) : Fee := ⟨f.fixed+c,f.each⟩

theorem Fee.eval_plus (f : Fee) (n c : ℕ) : (f.plus c).eval n = f.eval n+c := by
  simp only [Fee.plus,Fee.eval]
  omega

theorem switch_spec (out : (test z).1 = (z,b)) (work : (test z).2 ≤ c)
    (a : b = true → Transition p M z z' P R Q f)
    (r : b = false → Transition q M z z' P R Q f) :
    Transition (switch test p q) M z z' P R Q (f.plus (c+2)) := by
  intro s x k start ok live
  cases b
  · obtain ⟨e,i,t,h⟩ := r rfl s x k start ok live
    simp only [switch,Cost.bind,frame,out,branch,ret,Bool.false_eq_true,ite_false,Fee.eval_plus]
    exact ⟨e,i,t,by omega⟩
  · obtain ⟨e,i,t,h⟩ := a rfl s x k start ok live
    simp only [switch,Cost.bind,frame,out,branch,ret,ite_true,Fee.eval_plus]
    exact ⟨e,i,t,by omega⟩

end GMP.Queries.Stack
