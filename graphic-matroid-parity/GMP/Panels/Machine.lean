import GMP.Panels.Moved
import GMP.Panels.CutStream
import GMP.Panels.Ascending
import GMP.Panels.Families

/-!
# The five passes of the commitment routine

The stack is realized once. Its actual contacts are then used for
retiring the old families, for closing the selected positions, for
filtering the still-open units, and finally for the numerical advances.
-/

namespace GMP.Panels.Commit

open GMP.Cost GMP.Shell Colors Dispatch Stack Ancestry

abbrev Log := (Policy × Ledger) × Groups × Array RawAt
abbrev Timing := Cuts.Info × Cuts.Links × Array ℕ
abbrev Files := Log × Timing
abbrev Aux := Files × Book
abbrev Machine (S : Type) := (ℕ × Buffer) × Files × Ticket S

variable {S : Type} (E : Staged S) (q : Directory S)

def resolveStack (z : Machine S) : Run (Machine S) :=
  let r := frame (realize E) ((z.2.1,z.2.2.2.2),z.1,z.2.2.1,z.2.2.2.1)
  ((r.1.2.1,r.1.1.1,r.1.2.2.1,r.1.2.2.2,r.1.1.2),r.2)

def retireStack (z : Machine S) : Run (Machine S) :=
  let r := frame (families q) ((z.1.1,z.2.1),z.1.1,z.1.2,z.2.2)
  (((r.1.1.1,r.1.2.1),r.1.1.2,r.1.2.2),r.2)

def fileStack (z : Machine S) : Run (Machine S) :=
  let j := z.2.1.1
  let r := frame (commitSlots q) ((z.1.1,j.2.2,z.2.1.2),z.1.1,z.1.2,j.1,j.2.1,z.2.2)
  let docket := r.1.2.2
  (((r.1.1.1,r.1.2.1),((docket.1,docket.2.1,r.1.1.2.1),r.1.1.2.2),docket.2.2),r.2)

def refreshStack (z : Machine S) : Run (Machine S) :=
  let j := z.2.1.1
  let A := z.2.1.2
  let r := frame (Cuts.refresh q) ((z.1.1,j.1.1,j.2.1),z.1.1,z.1.2,
    ((j.1.1.1,j.1.2),j.2.2),A.1,A.2.1,A.2.2,z.2.2)
  let w := r.1.2.2.1
  let t := r.1.2.2.2
  let log : Log := ((r.1.1.2.1,w.1.2),r.1.1.2.2,w.2)
  (((r.1.1.1,r.1.2.1),(log,t.1,t.2.1,t.2.2.1),t.2.2.2),r.2)

def advanceStack (z : Machine S) : Run (Machine S) :=
  let r := frame (advance q) ((z.1.1,z.2.1,z.2.2.2.2),z.1.1,(z.1.2,z.2.2.1),z.2.2.2.1)
  (((r.1.1.1,r.1.2.1.1),r.1.1.2.1,r.1.2.1.2,r.1.2.2,r.1.1.2.2),r.2)

def execute (z : Machine S) : Run (Machine S) :=
  Cost.bind (resolveStack E z) fun a =>
  Cost.bind (retireStack q a) fun b =>
  Cost.bind (fileStack q b) fun c =>
  Cost.bind (refreshStack q c) fun d =>
  advanceStack q d

theorem resolveStack_checked : Checked Bit (resolveStack E) := by
  certify_cost [Checked.frame (W := Files × Store) (realize_checked E)]

theorem retireStack_checked : Checked Bit (retireStack q) := by
  certify_cost [Checked.frame (W := ℕ × Files) (families_checked q)]

theorem fileStack_checked : Checked Bit (fileStack q) := by
  certify_cost [Checked.frame (W := ℕ × Array RawAt × Timing) (commitSlots_checked q)]

theorem refreshStack_checked : Checked Bit (refreshStack q) := by
  certify_cost [Checked.frame (W := ℕ × Policy × Groups) (Cuts.refresh_checked q)]

theorem advanceStack_checked : Checked Bit (advanceStack q) := by
  certify_cost [Checked.frame (W := ℕ × Files × Store) (advance_checked q)]

theorem execute_checked : Checked Bit (execute E q) := by
  certify_cost [resolveStack_checked E,retireStack_checked q,fileStack_checked q,
    refreshStack_checked q,advanceStack_checked q]

end GMP.Panels.Commit
