import FastLDMI.Blocking.Pipe.Tier.LiteSessionValid

/-! Specialization to finite indexed columns. Checkpoint bisection issues the same numeric responses and exactly the clock used for the external rounds bill. -/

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
namespace Hardware

open Station
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}
variable {g : Pilot w rq hs} {p p₀ p₁ : Backend I K D}
   {i j n limit budget storage : ℕ} {xs : List (Bid D I K)}

variable {N cost : ℕ} {V Y : Type} {z : Artifact D (Fin N) X K}
    {w' : Zone (Fin N) X K} {rq' : Room w'.plan.slot}
    {hs' : List (Finset (Fin N))} {g' : Pilot w' rq' hs'}
    {A' : Fin N → Fin N → K} {xs' : List (Bid D (Fin N) K)}

theorem Callback.online (a : Callback A' μ g' storage limit xs' z)
    (h : Suitable A' μ g') {supplier : Numeric.Service N V Y K}
    (v : supplier.Valid cost) (e : supplier.value = w'.matrix) :
    Session A' μ g' (Backend.numeric g'.base w'.plan.row D supplier) storage limit xs'
      z (Numeric.rounds supplier z.value.1) := by
  have ok := Backend.numeric_ok v g'.base w'.plan.row D
  rw [e] at ok
  rw [←Backend.exact_rounds (a₀:=g'.base) (o₀:=w'.plan.row) v]
  exact a.served h ok


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

