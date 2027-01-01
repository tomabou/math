import FastLDMI.Audit.MutableLease.Batch
import FastLDMI.Audit.Epoch.ReadBack

/-! # Separating the edited tables inside each replayed layer

The list of layers is evidence, not storage accessed by the controller.
For each layer, the two input streams and initial book already determine
the entire ordered list of edit witnesses. -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
  Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Steps EpochAudit
noncomputable section

set_option maxHeartbeats 190000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 2300


structure Passage (I X K : Type) [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] where
  zone : Zone I X K
  packets : List (PacketLog I X K)

structure Account (I X K A : Type) [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] where
  value : A
  other : ℕ
  layers : List (Passage I X K)

variable {I X K D A : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {L clear : Finset I}
    {r : LocalData I K} {M : I → I → K} {hs : List (Finset I)}
    {d : Digest I X K} {doc : Dossier I X K} {rs : List (Reply I K)}
    {ps : List (PacketLog I X K)}
local notation "Packets" => List (PacketLog I X K)
local notation "Replies" => List (Reply I K)

namespace Passage

def body (u : Passage I X K) : Report I X K Replies :=
  process u.zone u.packets (CacheBook.start u.zone,u.zone.plan.base)

def charge (clear : Finset I) (u : Passage I X K) :=
  spentWith u.zone clear u.body.edits

def Verified (clear : Finset I) (u : Passage I X K) :=
  let s := u.packets.flatMap PacketLog.strokes
  let a := u.packets.flatMap PacketLog.answers
  Tokens.Scan u.zone s a (CacheBook.start u.zone,u.zone.plan.base)
    (packetList u.zone u.packets) ∧
  FromHandle u.zone clear u.body (packetList u.zone u.packets)

theorem certified (e : clear = ∅) (u : Passage I X K)
    (h : ∀ p ∈ u.packets, p.valid) : u.Verified clear :=
  ⟨Tokens.parse _ _ ⟨h,rfl,rfl⟩,handle _ _ e _ _ (process_exact _ _ _)⟩

end Passage

namespace Account

def fixed (p : Account I X K A) : MM.Result A := ⟨p.value,p.other⟩

def charge (clear : Finset I) (p : Account I X K A) :=
  (p.layers.map (Passage.charge clear)).sum

def total (clear : Finset I) (p : Account I X K A) : MM.Result A :=
  ⟨p.value,p.other + p.charge clear⟩

def Valid (clear : Finset I) (p : Account I X K A) :=
  ∀ u ∈ p.layers, Passage.Verified clear u

def plain (I X K : Type) [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] (p : MM.Result A) : Account I X K A :=
  ⟨p.value,p.cost,[]⟩

theorem total_plain (clear : Finset I) (p : MM.Result A) :
    (plain I X K p).total clear = p := rfl

end Account

end
end FastLDMI.Audit.MutableLease
