import GMP.Panels.Toggle

/-!
# One trial, including realization and closure

The numerical implementation provides a checked program for committing
a successful stack. It may replace the displayed witness before
committing. The same stack, now holding the realized choices, is used
to toggle the input labels. A failed trial bypasses both operations.
-/

namespace GMP.Panels.Stack

open GMP.Cost Colors Dispatch

structure Backend (S : Type) where
  service : Service S
  commit : Routine Bit (Work S × ℕ) (Work S)

abbrev Payload (S : Type) := Work S × Output
abbrev Winner (S : Type) := (ℕ × Output) × Work S

variable {S : Type} (D : Backend S)

def winner (p : Winner S) : Run (Payload S) :=
  Cost.bind (frame D.commit.run (p.1,p.2,p.1.1)) fun z =>
  let t := frame annotate (z.2.1,(z.1.1,z.2.2),z.1.2)
  (((t.1.1,t.1.2.1),t.1.2.2),t.2)

def trial (p : Payload S × Keys) : Run (Payload S × Bool) :=
  Cost.bind (frame (ask D.service) ((p.2.1,p.1.2),p.1.1,p.2)) fun z =>
  branch (ret z.2.2)
    (fun _ =>
      let t := winner D (z.1,z.2.1)
      ((t.1,true),t.2))
    (fun _ => ret ((z.2.1,z.1.2),false))

theorem winner_checked : Checked Bit (winner D) := by
  certify_cost [Checked.frame (W := ℕ × Output) D.commit.checked,
    Checked.frame (W := Desk S) annotate_checked]

theorem trial_checked : Checked Bit (trial D) := by
  certify_cost [Checked.frame (W := ℕ × Output) (ask_checked D.service),winner_checked D]

theorem trial_no (w : Work S) (o : Output) (k : Keys)
    (miss : (ask D.service (w,k)).1.2 = false) :
    let z := ask D.service (w,k)
    trial D ((w,o),k) = (((z.1.1,o),false),z.2+2) := by
  simp only [trial,Cost.bind,branch,frame,miss,ret,Bool.false_eq_true,ite_false]

theorem trial_yes (w : Work S) (o : Output) (k : Keys)
    (hit : (ask D.service (w,k)).1.2 = true) :
    let z := ask D.service (w,k)
    let t := winner D ((k.1,o),z.1.1)
    trial D ((w,o),k) = ((t.1,true),z.2+t.2+2) := by
  simp only [trial,Cost.bind,branch,frame,hit,ret,ite_true,Prod.mk.injEq,true_and]
  omega

theorem winner_eq {n : ℕ} (w : Work S) (l : Labels) (m : Mask)
    {h : ℕ} {p : List (Fin n × Fin n)}
    (record : Stored (D.commit.run (w,h)).1.2 p) (count : p.length = h+1) :
    let t := D.commit.run (w,h)
    winner D ((h,l,m),w) = ((t.1,l,applyPath l m p),t.2+4+23*(h+1)) := by
  cases p with
  | nil => simp at count
  | cons ij path =>
    obtain ⟨i,j⟩ := ij
    have eq := Nat.succ.inj count
    have out := annotate_eq l m record
    rw [eq] at out
    simp only [winner,Cost.bind,frame,out,Prod.mk.eta,Prod.mk.injEq,true_and]
    omega

end GMP.Panels.Stack
