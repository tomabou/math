import FastLDMI.Audit.Refund.Chronology
import FastLDMI.Blocking.Pipe.Tier.LiteDeskOK

/-! # Single commands and the two locker write primitives -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}
open Finset LDMI Micro Arms.Dag Spool
open Flow Hardware

variable {I K D P Q : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
    [Fintype X] {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {w : Zone I X K} {rq : Room w.plan.slot}

open Station
set_option maxRecDepth 2400
set_option synthInstance.maxSize 2200
set_option linter.unusedSectionVars false

namespace Batch
theorem fuse (u : Registry q) (x y : X) (s : Workspace X) :
    (one (.fuse x y) s).Billed u (u.combine x y).value (u.combine x y).cost :=
  billed_one u (.fuse x y) s

theorem add (u : Registry q) (x : X) (z : Bool) (s : Workspace X) :
    (one (.add x z) s).Billed u (u.insertOne x z).value (u.insertOne x z).cost :=
  billed_one u (.add x z) s

theorem find (u : Registry q) (x : X) (s : Workspace X) :
    (one (.find x) s).Billed u u (u.proxy x).cost :=
  billed_one u (.find x) s

end Batch

namespace Lock

def fuse (s : Workspace X) (x y : X) : Batch X :=
  (Batch.one (.fuse x y) s).join (.idle X (callWith 3 + localOps 5 0 5))

def write (s : Workspace X) (x : X) (z : Bool) : Batch X :=
  (Batch.one (.add x z) s).join (.idle X (callWith 3 + 2*store1 + localOps 6 0 5))

def Covers (f : Batch X) (u : Locker q I K) (r : Result (Locker q I K)) : Prop :=
  f.Billed u.names r.value.names r.cost

def Posts (f : Batch X) (u : Locker q I K) (r : Result (Parcel q I K)) : Prop :=
  f.Billed u.names r.value.locker.names r.cost

theorem combine (s : Workspace X) (u : Locker q I K) (x y : X) :
    Covers (fuse s x y) u (u.combine x y) := by
  simp only [Covers,Locker.combine,fuse]
  exact ((Batch.fuse u.names x y s).extend _).move (by omega)

theorem place (s : Workspace X) (u : Locker q I K) (i : X) (ls : List X)
    (x : I → K) (z : Bool) : Covers (write s i z) u (u.place i ls x z) := by
  simp only [Covers,Locker.place,write]
  exact ((Batch.add u.names i z s).extend _).move (by omega)

theorem Covers.post {f : Batch X} {u : Locker q I K} {r : Result (Locker q I K)}
    (h : Covers f u r) (n : ℕ) {t : Result (Parcel q I K)}
    (e : r.value.names = t.value.locker.names) (c : r.cost + n = t.cost) :
    Posts (f.join (.idle X n)) u t := by
  unfold Covers at h
  rw [Posts,← e,← c]
  exact h.extend n

end Lock

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
