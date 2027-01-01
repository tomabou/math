import FastLDMI.Audit.SheetLease.Schedule
import FastLDMI.Audit.CallTree.Physical

/-!
# Exact restricted and residual clocks in the controller forest

Unchanged events retain their original typed executions. Neither their
duration nor a new figure for the replacement is passed to a branching
operation.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.SheetLease
open Arbor Tier
open PrivateBatch (paid)
noncomputable section
set_option maxHeartbeats 46000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 2600

open Global CallTree Reduction.Physical
variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
  (n x y : ℕ) (h : 0 < m) (p : Bank m (labels n x y) K)

def pick : Bottom (Raw.package n x y h p) → Option (Cmd p)
  | .nested (.engine (.command c)) => some c
  | _ => none

def outside (b : Bottom (Raw.package n x y h p)) :=
  match pick n x y h p b with
  | none => b.cost
  | some c => if active c.request then 0 else b.cost

theorem balance (b : Bottom (Raw.package n x y h p)) :
    b.cost = outside n x y h p b + (pick n x y h p b).elim 0 select := by
  cases b with
  | reduction | scaling => exact (Nat.add_zero _).symm
  | nested l =>
    cases l with
    | entry | retrieval | finalOp | field => exact (Nat.add_zero _).symm
    | engine a =>
      cases a with
      | instruction => exact (Nat.add_zero _).symm
      | command c =>
        change 0 + c.ticks =
          (if active c.request then 0 else 0 + c.ticks) + (if active c.request then c.ticks else 0)
        split <;> omega

theorem split_cost (l : List (Bottom (Raw.package n x y h p))) :
    (l.map Bottom.cost).sum = (l.map (outside n x y h p)).sum +
      ((l.filterMap (pick n x y h p)).map select).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons,balance n x y h p b,ih,List.map_cons,List.sum_cons,
      List.filterMap_cons]
    cases pick n x y h p b with
    | none =>
      simp only [Option.elim_none]
      omega
    | some c =>
      simp only [Option.elim_some,List.map_cons,List.sum_cons]
      omega

def requests (f : CallTree.Forest (Raw.package n x y h p)) :=
  (CallTree.leaves f).filterMap (pick n x y h p)

def untouched (f : CallTree.Forest (Raw.package n x y h p)) :=
  ((CallTree.leaves f).map (outside n x y h p)).sum

theorem forest_clock (f : CallTree.Forest (Raw.package n x y h p)) {G : MM.Kernels}
    (b : Installed G p) {j t} (d : Schedule G (requests n x y h p f) j t) :
    CallTree.total f = untouched n x y h p f + Subcalls.elapsed t := by
  rw [d.ticks b]
  exact split_cost n x y h p (CallTree.leaves f)


end
end FastLDMI.Audit.SheetLease
