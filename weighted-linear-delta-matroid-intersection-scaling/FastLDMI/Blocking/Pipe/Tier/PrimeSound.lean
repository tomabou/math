import FastLDMI.Blocking.Pipe.Tier.PrimeLink

/-! The pulse sent by the installed reader equals the ordinary charged pulse, including the exact report list. -/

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
abbrev Hearing (I X K : Type) :=
  Inbox I K → Option (Mail X I K) →
    Result (Output I (Packet I X K) (Option (Mail X I K)) × List Bool)

def listening (b : Stage w rq) (listen : Hearing I X K) :
    Chip I K (Cable.bare I (Envelope X I K)) (Cable.bare I (Packet I X K)) where
  State := Option (Mail X I K)
  Note := Bool
  bank _ := 0
  poll := listen
  take m s x :=
    let p := unwrap b.area m x
    let r := receive s p
    ⟨(r.value,[]),r.cost⟩

def address (b : Stage w rq) (v : Seed I X K) : Hearing I X K :=
  (listenTags b.area (accept b v)).poll

theorem Installed.address_eq (j : Installed (use w 0) rq μ c) (b : Stage w rq) :
    address b c = (listen b.toLayout w.matrix (reader b) (flags ..)).poll := by
  funext m x
  simp only [address,j.accept_eq b,listenTags,listen,adapt,reader,routine,flags]
  cases h : (acceptMail b x).value <;> rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

