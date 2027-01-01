import FastLDMI.Audit.SheetLease.Installed

/-!
# Scheduled low commands

The selection below is by the request tag, not by comparing two
extensional Pulse results. Unaffected calls contribute to the residual
ledger and do not enter the restricted schedule.
-/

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

def active : Marker m i → Bool
  | .consume _ | .prepare _ => true
  | _ => false

abbrev Cmd (p : Bank m i K) := CallTree.Command (Raw.machine p)

def select (c : Cmd p) := if active c.request then c.ticks else 0

def observe (G : MM.Kernels) (c : Cmd p) : Requests m i K → Tape → Prop :=
  match c.request with
  | .consume b => marked G p c.source.raw b c.result
  | .prepare L => prepared G p c.source.raw L c.result
  | _ => fun j l => j = [] ∧ l = []

variable (h : Installed G p)
include h

theorem exists_one (c : Cmd p) : ∃ j l, observe G c j l ∧ elapsed l = select c := by
  obtain ⟨⟨B,r⟩,q,y,k,d⟩ := c
  change Global.execute p B r q y k at d
  cases q with
  | consume b => exact (captures_marked h B r b (x:=y) (k:=k)).mp d
  | prepare L => exact (captures_prepared h B r L (x:=y) (k:=k)).mp d
  | _ => exact ⟨[],[],⟨rfl,rfl⟩,rfl⟩

theorem single_one {c : Cmd p} {a b : Requests m i K} {l r : Tape}
    (d : observe G c a l) (e : observe G c b r) : a = b ∧ l = r := by
  unfold observe at d e
  generalize c.request = q at *
  cases q with
  | consume z => exact ((marked_ok h _ z).single d e).2
  | prepare z => exact ((prepared_ok h _ z).single d e).2
  | _ => exact ⟨d.1.trans e.1.symm,d.2.trans e.2.symm⟩

theorem visible_one {c : Cmd p} {a : Requests m i K} {l : Tape}
    (d : observe G c a l) : PrivateBatch.Layout Job.block a l := by
  unfold observe at d
  generalize c.request = q at *
  cases q with
  | consume z => exact (marked_ok h _ z).placed d
  | prepare z => exact (prepared_ok h _ z).placed d
  | _ => exact d.1.symm ▸ PrivateBatch.Layout.empty l

theorem cost_one {c : Cmd p} {a : Requests m i K} {l : Tape}
    (d : observe G c a l) : elapsed l = select c := by
  obtain ⟨_,_,v,b⟩ := exists_one h c
  obtain ⟨rfl,rfl⟩ := single_one h d v
  exact b


end
end FastLDMI.Audit.SheetLease
