import FastLDMI.Blocking.Pipe.Tier.LiteBurstRun

/-! # An execution charging the full poll and take clocks without balance adjustments -/

namespace FastLDMI
open LDMI Matrix
open Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset Micro Arms.Dag
open MM (Result)
open Control
noncomputable section
namespace Pairing

set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
set_option maxHeartbeats 290000

variable {I X K D : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
  [Fintype I] [Fintype X]

open Flow Hardware
variable {P Q R : Type} {α : Cable I P} {β : Cable I Q}

def rawBurst (L : ℕ) (u : Chip I K α β) (rec : Receipt I K D β.Wire)
    (M : Station.Inbox I K) :
    ℕ → Finset I → u.State → List α.Wire →
      Result (Delivery I D α.Wire β.Wire u.State)
  | 0,E,s,xs => ⟨.stop E s xs true,haltTime⟩
  | n+1,E,s,xs =>
    let a := u.poll M s
    let v := askTime + dispatchTime
    match a.value.1 with
    | none =>
      match xs with
      | [] => ⟨.stop E s [] false,v+a.cost+waitingTime⟩
      | x::ys =>
        let b := u.take M s x
        let t := rawBurst L u rec M n E b.value.1 ys
        ⟨t.value,v+a.cost+takeTime+dispatchTime+b.cost+t.cost⟩
    | some (e,y) =>
      let t := rawBurst L u rec M (n+1-checkout L E e) (register E e.column) y xs
      ⟨t.value.post rec E e,v+a.cost+giveTime+checkTime E e+rec.time e+messageTime e.message+t.cost⟩
termination_by n _ _ _ => n
decreasing_by
  · omega
  · simp only [checkout];split_ifs <;> omega

end Pairing
end
end FastLDMI
