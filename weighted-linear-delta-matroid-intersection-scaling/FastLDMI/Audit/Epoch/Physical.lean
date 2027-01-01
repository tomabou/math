import FastLDMI.Audit.Epoch.RenderExact
import FastLDMI.Audit.Epoch.Fit
import FastLDMI.Audit.Epoch.Draw

/-! Physical execution of one pump. In particular, the table argument
M remains fixed throughout the recursion. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
open Finset LDMI Micro Arms.Dag Spool Control Lite Lite.Station
noncomputable section

variable {I X K D P Q R J : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {C E F G L : Finset I} {A : I → I → K}
    {p : Driver I P Q R} {s : R} {g : P → R} {e : Pulse I Q} {k : Controller w p}
    {v : Tower I Q J} {τ : Tower I P R} {μ : List X} {hs : List (Finset I)}
    {n m t W cap fuel batch lim : ℕ} {xs : List P} {recpt : Receipt I K D Q}

def physicalPump (r : LocalData I K) (M : I → I → K) (code : Controller w p) (recpt : Receipt I K D Q) (L : ℕ) :
    ℕ → Finset I → R → List P → MM.Result (Delivery I D P Q R)
  | 0,C,s,xs => ⟨.stop C s xs true,haltTime⟩
  | n+1,C,s,xs =>
    let a := poll r M code s
    let t := askTime + a.cost
    match a.value with
    | none =>
      match xs with
      | [] => ⟨.stop C s [] false,t+waitingTime⟩
      | x::ys =>
        let b := load r M code s x
        let u := physicalPump r M code recpt L n C b.value ys
        ⟨u.value,t+takeTime+b.cost+u.cost⟩
    | some (e,y) =>
      let c := checkout L C e
      let u := physicalPump r M code recpt L (n+1-c) (register C e.column) y xs
      ⟨u.value.post recpt C e,t + giveTime + checkTime C e + recpt.time e +
        messageTime e.message + u.cost⟩
termination_by n _ _ _ => n
decreasing_by
  · omega
  · have := checkout_pos L C e
    omega

variable {a : Signal I P} {b : Signal I Q} {f : Rule k a b}
    {u v : Tag I} {us vs ys : List (Tag I)} {r : LocalData I K}
    {M : I → I → K} {s' : R} {rs : List P} {qs : List Q}
    {hard : Bool} {j : Spool.Bill I}

theorem physicalPump_eq (v₀ : Local r w) (d : w.stock = ∅)
    (h : ∀ i ∈ C, M i = w.matrix i)
    (q : Check f C batch cap E s u xs us s' v rs vs qs ys hard j) :
    physicalPump r M k recpt batch cap E s xs = pump k recpt batch cap E s xs := by
  induction q with
  | stop => rw [physicalPump,pump]
  | idle e₀ m =>
    rw [physicalPump,pump_empty m]
    simp only [poll_eq v₀ h e₀,k.look_eq,report,m,Scalar.poll]
  | take e₀ m _ _ ih =>
    rw [physicalPump,pump_take m]
    simp only [poll_eq v₀ h e₀,k.look_eq,report,m,Scalar.poll,
      load_eq v₀ d,k.read_eq m,ih]
  | give e₀ m _ _ ih =>
    rw [physicalPump.eq_def,pump_give m]
    simp only [poll_eq v₀ h e₀,k.look_eq,report,m,Scalar.poll,checkout_eq,register_eq,ih]

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.EpochAudit
