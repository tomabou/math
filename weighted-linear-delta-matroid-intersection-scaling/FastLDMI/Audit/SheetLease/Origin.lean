import FastLDMI.Audit.SheetLease.Source
import FastLDMI.Audit.SheetLease.Schedule

/-! # The source of every actual read in each occupied interval -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Global Subcalls
variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K] {p : Bank m i K} {G : MM.Kernels}

variable {cs : List (Cmd p)} {j : Requests m i K} {l : Tape}

/-- The outer interval and the inner access log belong to the same actual
arguments. The retained cell comes from the initial table or the last write
to that cell, and the old pointer survives every later prefix. -/
theorem Schedule.reads (d : Schedule G cs j l) (h : Installed G p) {z} (e : z ∈ j) :
    (∃ L R, l = L ++ z.issue.tape ++ R) ∧
    z.issue.val = z.old.val ∧ elapsed z.issue.tape = z.old.time ∧
    ∃ Q, Safe (History.begin z.matrix) z.issue.calls Q ∧ Q.Shows z.old.val.1 ∧
      Q.next = serial z.issue.calls ∧
      ∀ a b i g, z.issue.calls = a ++ .retain i g :: b →
        ∃ P, Safe (History.begin z.matrix) a P ∧ P.row (P.head i) = some g ∧
          Origin z.matrix i g a P ∧ Holds i g b P Q := by
  obtain ⟨s,v,t,Q,u,c,_⟩ := d.pinned h e
  refine ⟨s,v,t,Q,u,c,?_,?_⟩
  · simpa only [History.begin,Nat.zero_add] using u.serial_eq
  · intro a b i g f
    rw [f] at u
    exact lineage u


end
end FastLDMI.Audit.SheetLease
