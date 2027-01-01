import FastLDMI.Audit.SheetLease.Growth
import FastLDMI.Audit.SheetLease.Invocation

/-! # A growth execution with its finalizer expanded at the actual argument -/

namespace FastLDMI.Audit.SheetLease.Growth
open Subcalls PrivateBatch
noncomputable section
set_option maxHeartbeats 46000

variable {A B C V W K : Type} (w : Pages A B C)
    (g : B × ℕ × ℕ → Service V W K C) (R D : ℕ)

def Recorded (a : A × ℕ) (y : C) (j : List (Job V W K)) (l : Tape) :=
  ∃ z r, Prefix w R D a z r ∧ y = (g z).val ∧ j = (g z).calls ∧ l = r ++ (g z).tape ++ leave

variable {w g R D} {a : A × ℕ} {x y : C} {i j : List (Job V W K)} {l k : Tape}

theorem Recorded.fixed (d : Recorded w g R D a x i l) (e : Recorded w g R D a y j k) :
    x = y ∧ i = j ∧ l = k := by
  obtain ⟨_,_,u,rfl,rfl,rfl⟩ := d
  obtain ⟨_,_,v,rfl,rfl,rfl⟩ := e
  obtain ⟨rfl,rfl⟩ := u.fixed v
  exact ⟨rfl,rfl,rfl⟩

variable [DecidableEq V] [Field K] [DecidableEq K]
variable (b : ∀ z, Verified (g z) (w.finish z))
include b

theorem Recorded.placed (d : Recorded w g R D a x i l) : PrivateBatch.Layout Job.block i l := by
  obtain ⟨z,r,_,_,rfl,rfl⟩ := d
  exact ((PrivateBatch.Layout.prepend (b z).2 r).finish leave)

theorem Recorded.erase (d : Recorded w g R D a x i l) :
    ∃ k, w.run R D a x k ∧ elapsed l = elapsed k := by
  obtain ⟨z,r,u,rfl,_,rfl⟩ := d
  rw [(b z).1.1]
  refine ⟨_,u.closed,?_⟩
  rw [append,append,append,append,exact_time (b z).1,count_eval]

theorem open_run (e : w.run R D a x k) :
    ∃ i l, Recorded w g R D a x i l ∧ elapsed l = elapsed k := by
  obtain ⟨z,r,d,rfl,rfl⟩ := split_run e
  refine ⟨_,_,⟨z,r,d,(b z).1.1.symm,rfl,rfl⟩,?_⟩
  rw [append,append,append,append,exact_time (b z).1,count_eval]

theorem equivalent {op : Scaling.Task (A × ℕ) C} (h : Exact op (w.run R D)) {t : ℕ} :
    op a x t ↔ ∃ i l, Recorded w g R D a x i l ∧ elapsed l = t := by
  rw [h]
  constructor
  · rintro ⟨k,u,rfl⟩
    exact open_run b u
  · rintro ⟨i,l,r,rfl⟩
    exact r.erase b

end
end FastLDMI.Audit.SheetLease.Growth
