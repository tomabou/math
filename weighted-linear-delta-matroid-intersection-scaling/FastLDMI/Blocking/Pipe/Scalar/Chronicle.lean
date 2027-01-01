import FastLDMI.Blocking.Pipe.Scalar.Bank

/-! Recording individual scalar transitions of the synchronous replay. A wait performs a final poll. Every other entry records exactly one consume or produce tick. -/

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

variable {v₁ v₂ : J} {z₀ : R × J} {bill₁ bill₂ : Spool.Bill I}
    {parent : Script X K D W τ} {child : Script X K D W v}
    {bound : w.size ≤ W}

variable {fn : P → R} {west east : List Q}
inductive StageEvent (I P Q R : Type)
  | receive : R → P → StageEvent I P Q R
  | send : R → Pulse I Q → StageEvent I P Q R

variable {events more : List (StageEvent I P Q R)}

inductive Log (p : Driver I P Q R) :
    R → List P → List Q → Bool → Spool.Bill I → List (StageEvent I P Q R) → Option R → Prop
  | wait {s fn} : p s = .need fn → Log p s [] [] false .empty [] (some s)
  | receive {s fn x xs ys win a events endAt} :
      p s = .need fn → Log p (fn x) xs ys win a events endAt →
      Log p s (x::xs) ys win (Spool.Bill.tick.join a) (.receive s x::events) endAt
  | send {s e t xs ys win a events endAt} :
      p s = .give e t → Log p t xs ys win a events endAt →
      Log p s xs (e.message.toList ++ ys) win (e.bill.join a) (.send s e::events) endAt
  | hit {s e t y} : p s = .give e t → e.message = some y →
      Log p s [] [y] true e.bill [.send s e] none

variable {endAt final : Option R}

theorem Log.row (h : Log p s xs ys win bill events endAt) :
    Row p s xs ys win bill := by
  induction h with
  | wait e => exact .wait e
  | receive e _ ih => exact .take e ih
  | send e _ ih => exact .give e ih
  | hit e g => exact .hit e g

theorem logExists (h : Row p s xs ys win bill) :
    ∃ events endAt, Log p s xs ys win bill events endAt := by
  induction h with
  | wait e => exact ⟨_,_,.wait e⟩
  | take e _ ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,.receive e h⟩
  | give e _ ih =>
    obtain ⟨_,_,h⟩ := ih
    exact ⟨_,_,.send e h⟩
  | hit e g => exact ⟨_,_,.hit e g⟩

theorem Log.count (h : Log p s xs ys win bill events endAt) :
    events.length = bill.ticks := by
  induction h <;> simp_all only [List.length_cons,List.length_nil,Spool.Bill.empty,
    Spool.Bill.join,Spool.Bill.tick,Pulse.bill,Nat.add_comm]

def Compatible (win : Bool) (xs us : List P) : Prop :=
  if win then xs <+: us ∨ us <+: xs else xs = us

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
