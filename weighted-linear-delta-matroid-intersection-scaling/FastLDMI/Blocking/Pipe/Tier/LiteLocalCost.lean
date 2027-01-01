import FastLDMI.Blocking.Pipe.Tier.LitePump

/-! Amortization of the two controller entries permits a long row only in the nonzero-combination branch or at a marked terminal. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {code : Controller L₀ W₀ p}

theorem stop_limit (u : ℕ) : haltTime ≤ pumpUnit u := by
  change 13 ≤ _
  unfold pumpUnit;omega

theorem wait_limit (k : Controller L₀ W₀ p) (h : p s = .need g) :
    askTime + (k.look s).cost + waitingTime ≤ pumpUnit W₀ := by
  have := k.poll_cost h
  change 5 + _ + 13 ≤ _
  unfold pumpUnit;omega

theorem take_limit (k : Controller L₀ W₀ p) (h : p s = .need g) (x : P) :
    askTime + (k.look s).cost + takeTime + (k.read s x).cost ≤ pumpUnit W₀ := by
  have a := k.poll_cost h
  have b := k.read_cost s x
  change 5 + _ + 15 + _ ≤ _
  unfold pumpUnit;omega

theorem give_limit (k : Controller L₀ W₀ p) (rc : Receipt I K D Q)
    (C : Finset I) (h : p s = .give e₀ r) :
    askTime + (k.look s).cost + giveTime + checkTime C e₀ + rc.time e₀ +
      messageTime e₀.message ≤ units L₀ e₀.bill * pumpUnit W₀ := by
  have a := k.send_cost h
  have b := checkTime_bound C e₀
  have c := rc.limit e₀
  have d := messageTime_bound e₀.message
  have t := tick L₀ e₀
  change 5 + _ + 21 + _ + _ + _ ≤ _
  rw [pumpUnit,Nat.mul_add,mul_left_comm (units L₀ e₀.bill) 130000]
  rw [mul_left_comm (units L₀ e₀.bill) 60000] at a
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

