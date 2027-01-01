import FastLDMI.Blocking.Pipe.Tier.PrimeSound

/-! Equality of the metered data movement alone, with all cable invariants erased. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Supplied

open Station Hardware
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

variable {c : Seed I X K} {ss : List (Seed I X K)}
set_option synthInstance.maxSize 2200
abbrev Send (I K Y : Type) :=
  Inbox I K → Option Y → Result (Output I Y (Option Y) × List Unit)

def wire {Y : Type} (pay : Send I K Y) : Chip I K (Cable.bare I Y) (Cable.bare I Y) where
  State := Option Y
  Note := Unit
  bank _ := 0
  poll := pay
  take _ _ x := ⟨(some x,[]),localOps 1 1 2⟩

def payLeft (e : Seed I X K) : Send I K (Shipment I X K) := (through (left e)).poll
def payRight (e : Seed I X K) : Send I K (Shipment I X K) := (through (right e)).poll
def payFirst (e : Seed I X K) : Send I K (Dispatch X I K) :=
  (through (fun x : Dispatch X I K => first e x.raw)).poll

theorem Installed.left_eq (j : Installed (use w 0) rq μ c) :
    payLeft c = (frontOne w).poll := by
  funext m u
  rw [payLeft,j.previous]
  cases u <;> rfl

theorem Installed.right_eq (j : Installed (use w 0) rq μ c) :
    payRight c = (frontTwo w).poll := by
  funext m u
  rw [payRight,j.next]
  cases u <;> rfl

theorem Installed.first_eq (j : Installed (use w 0) rq μ c) :
    payFirst c = (postOne w).poll := by
  funext m u
  rw [payFirst,j.forward]
  cases u <;> rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

