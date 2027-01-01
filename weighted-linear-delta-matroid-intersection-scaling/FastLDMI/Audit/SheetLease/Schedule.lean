import FastLDMI.Audit.SheetLease.Commands

/-! # Ordered and disjoint intervals for the selected calls -/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Global Subcalls
variable {m i : ℕ} {K : Type} [Field K] [DecidableEq K] {p : Bank m i K} {G : MM.Kernels}

inductive Schedule (G : MM.Kernels) :
    List (Cmd p) → Requests m i K → Tape → Prop
  | nil : Schedule G [] [] []
  | cons {c l a b u v} (head : observe G c a u) (tail : Schedule G l b v) :
      Schedule G (c::l) (a ++ b) (u ++ v)

variable (h : Installed G p)
include h

theorem ready (cs : List (Cmd p)) : ∃ j l, Schedule G cs j l := by
  induction cs with
  | nil => exact ⟨_,_,.nil⟩
  | cons c t ih =>
    obtain ⟨_,_,a,_⟩ := exists_one h c
    obtain ⟨_,_,b⟩ := ih
    exact ⟨_,_,.cons a b⟩

variable {cs : List (Cmd p)} {j b : Requests m i K} {l t : Tape}

theorem Schedule.fixed (a : Schedule G cs j l) (d : Schedule G cs b t) : j = b ∧ l = t := by
  induction a generalizing b t with
  | nil => cases d; exact ⟨rfl,rfl⟩
  | cons z _ ih =>
    cases d with
    | cons a k =>
      obtain ⟨rfl,rfl⟩ := single_one h z a
      obtain ⟨rfl,rfl⟩ := ih k
      exact ⟨rfl,rfl⟩

theorem Schedule.placed (a : Schedule G cs j l) : PrivateBatch.Layout Job.block j l := by
  induction a with
  | nil => exact .empty _
  | cons z _ ih => exact (visible_one h z).link ih

theorem Schedule.ticks (a : Schedule G cs j l) :
    elapsed l = (cs.map select).sum := by
  induction a with
  | nil => rfl
  | cons z _ ih =>
    rw [append,cost_one h z,ih,List.map_cons,List.sum_cons]

theorem Schedule.covered (a : Schedule G cs j l) :
    (j.map fun z => z.old.time).sum ≤ elapsed l := by
  simpa only [Job.cost] using (a.placed h).covered

theorem Schedule.pinned (a : Schedule G cs j l) {z : Job (Branches m i)
    (Branches m i ⊕ Branches m i) K} (d : z ∈ j) :
    (∃ L R, l = L ++ z.issue.tape ++ R) ∧ z.issue.val = z.old.val ∧
    elapsed z.issue.tape = z.old.time ∧
    ∃ Q, Safe (History.begin z.matrix) z.issue.calls Q ∧ Q.Shows z.old.val.1 ∧
      ∀ i g a c, z.issue.calls = a ++ .retain i g :: c →
        ∃ P, Safe (History.begin z.matrix) a P ∧ P.row (P.head i) = some g ∧
          Q.row (P.head i) = some g := by
  obtain ⟨L,R,t⟩ := (a.placed h).interval d
  rw [z.unfolds] at t
  exact ⟨⟨L,R,t⟩,z.same.1,exact_time z.same,z.frozen⟩

end
end FastLDMI.Audit.SheetLease
