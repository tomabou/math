import FastLDMI.Blocking.Pipe.Tier.LiteRate

/-! The checkpoint loop debits the same logical bill while accumulating measured costs from the weighted controller and checkout routines. -/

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

def pump (L : ℕ) (code : Controller L W₀ p) (recpt : Receipt I K D Q) :
    ℕ → Finset I → R → List P → MM.Result (Delivery I D P Q R)
  | 0,C,s,xs => ⟨.stop C s xs true,haltTime⟩
  | n+1,C,s,xs =>
    let a := code.look s
    let t := askTime + a.cost
    match a.value with
    | none =>
      match xs with
      | [] => ⟨.stop C s [] false,t+waitingTime⟩
      | x::ys =>
        let b := code.read s x
        let u := pump L code recpt n C b.value ys
        ⟨u.value,t+takeTime+b.cost+u.cost⟩
    | some (e,y) =>
      let c := checkout L C e
      let u := pump L code recpt (n+1-c) (register C e.column) y xs
      ⟨u.value.post recpt C e,t + giveTime + checkTime C e + recpt.time e +
        messageTime e.message + u.cost⟩
termination_by n _ _ _ => n
decreasing_by
  · omega
  · simp only [checkout]
    split_ifs <;> omega

theorem pump_empty (h : p s = .need g) :
    pump L₀ code recpt (n+1) cache s [] =
      ⟨.stop cache s [] false,askTime + (code.look s).cost + waitingTime⟩ := by
  rw [pump]
  simp only [code.look_eq,report,h,poll]

theorem pump_take {g : P → R} (h : p s = .need g) :
    pump L₀ code recpt (n+1) cache s (d₀::xs) =
      let u := pump L₀ code recpt n cache (g d₀) xs
      ⟨u.value,askTime+(code.look s).cost+takeTime+(code.read s d₀).cost+u.cost⟩ := by
  rw [pump]
  simp only [code.look_eq,report,h,poll,code.read_eq h]

theorem pump_give (h : p s = .give e₀ r) :
    pump L₀ code recpt (n+1) cache s xs =
      let u := pump L₀ code recpt (n+1-e₀.bill.gas L₀ cache) (e₀.bill.stock cache) r xs
      ⟨u.value.post recpt cache e₀,askTime + (code.look s).cost + giveTime +
        checkTime cache e₀ + recpt.time e₀ + messageTime e₀.message + u.cost⟩ := by
  rw [pump.eq_def]
  simp only [code.look_eq,report,h,poll,checkout_eq,register_eq]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

