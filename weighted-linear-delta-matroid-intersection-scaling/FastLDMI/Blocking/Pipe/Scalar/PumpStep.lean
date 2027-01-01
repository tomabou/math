import FastLDMI.Blocking.Pipe.Scalar.Pump

/-! One-step equations for the counted producer loop. Both branches inspect the very value returned by the polling program. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
noncomputable section
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
    {c : Machine I X}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {P Q R J B₁ B₂ : Type} {m n t u : ℕ}
    {f : P → Q} {g : P → R} {h : P → J}

variable {P₀ P₁ Q₀ Q₁ R₀ R₁ D : Type}
    {f₀ : P → P} {g₀ : Q → Q} {r₀ : R → J → Prop}
    {p : Driver I P Q R} {q : Driver I P Q J}
    {s : R} {y₀ : J} {xs us : List P} {ys zs : List Q}
    {win : Bool} {bill : Spool.Bill I}
    {a₀ a₁ : Assembly I P} {b₀ b₁ : Assembly I Q}

variable {μ : List X} {h₀ h₁ : Assembly I (Mail X I K)}
    {hs : List (Finset I)} {cap L₀ W : ℕ} {link : Memo.Link X I K}
    {v : Tower I Q J} {τ : Tower I P R}
    {F₀ F₁ : Finset I}

variable {cache cache' : Finset I} {r : R} {v₀ : Q} {d₀ : P}
    {e₀ : Pulse I Q} {code : Controller w p} {recpt : Receipt I K D Q}
    {hard : Bool} {a b c₀ cost fuel n₀ : ℕ}

open Control

def pumpUnit (W : ℕ) := 130000 * W + 100

theorem pump_empty (h : p s = .need g) :
    pump code recpt L₀ (n+1) cache s [] =
      ⟨.stop cache s [] false,askTime + (code.look s).cost + waitingTime⟩ := by
  rw [pump]
  simp only [code.look_eq,report,h,poll]

theorem pump_take {g : P → R} (h : p s = .need g) :
    pump code recpt L₀ (n+1) cache s (d₀::xs) =
      let u := pump code recpt L₀ n cache (g d₀) xs
      ⟨u.value,askTime+(code.look s).cost+takeTime+(code.read s d₀).cost+u.cost⟩ := by
  rw [pump]
  simp only [code.look_eq,report,h,poll,code.read_eq h]

theorem pump_give (h : p s = .give e₀ r) :
    pump code recpt L₀ (n+1) cache s xs =
      let u := pump code recpt L₀ (n+1-e₀.bill.gas L₀ cache) (e₀.bill.stock cache) r xs
      ⟨u.value.post recpt cache e₀,askTime + (code.look s).cost + giveTime +
        checkTime cache e₀ + recpt.time e₀ + messageTime e₀.message + u.cost⟩ := by
  rw [pump.eq_def]
  simp only [code.look_eq,report,h,poll,checkout_eq,register_eq]

theorem stop_limit (w : Zone I X K) : haltTime ≤ pumpUnit w.size := by
  change 13 ≤ _
  unfold pumpUnit;omega

theorem wait_limit (k : Controller w p) (s : R) :
    askTime + (k.look s).cost + waitingTime ≤ pumpUnit w.size := by
  have := k.look_time s
  change 5 + _ + 13 ≤ _
  unfold pumpUnit;omega

theorem take_limit (k : Controller w p) (s : R) (x : P) :
    askTime + (k.look s).cost + takeTime + (k.read s x).cost ≤ pumpUnit w.size := by
  have a := k.look_time s
  have b := k.read_time s x
  change 5 + _ + 15 + _ ≤ _
  unfold pumpUnit;omega

theorem give_limit (k : Controller w p) (s : R) (rc : Receipt I K D Q)
    (C : Finset I) (e : Pulse I Q) :
    askTime + (k.look s).cost + giveTime + checkTime C e + rc.time e +
      messageTime e.message ≤ pumpUnit w.size := by
  have a := k.look_time s
  have b := checkTime_bound C e
  have c := rc.limit e
  have d := messageTime_bound e.message
  change 5 + _ + 21 + _ + _ + _ ≤ _
  unfold pumpUnit;omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
