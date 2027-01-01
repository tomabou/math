import FastLDMI.Blocking.Pipe.Tier.LiteAmplify

/-! A weighted streaming controller. Only an announced full pulse may perform the additional column-sized computation. -/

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

def units (L : ℕ) (a : Spool.Bill I) := a.ticks + L*a.full

theorem add (L : ℕ) (a b : Spool.Bill I) :
    units L (a.join b) = units L a + units L b := by
  simp only [units,Spool.Bill.join,mul_add];omega

theorem room (L : ℕ) (a : Spool.Bill I) (C : Finset I) :
    units L a ≤ a.gas L C := by
  simp only [units,Spool.Bill.gas,mul_add];omega

theorem tick (L : ℕ) (e : Pulse I Q) : 1 ≤ units L e.bill := by
  simp [units,Pulse.bill]

structure Controller (L W : ℕ) (p : Driver I P Q R) where
  look : R → Result (Output I Q R)
  read : R → P → Result R
  look_eq : ∀ s, (look s).value = report p s
  read_eq : ∀ {s g}, p s = .need g → ∀ x, (read s x).value = g x
  poll_cost : ∀ {s g}, p s = .need g → (look s).cost ≤ 60000*W
  read_cost : ∀ s x, (read s x).cost ≤ 60000*W
  send_cost : ∀ {s e t}, p s = .give e t →
    (look s).cost ≤ units L e.bill * (60000*W)

inductive Script (I K D : Type) (L W : ℕ) :
    {P R : Type} → Tower I P R → Type 1
  | finish : Script I K D L W .endpt
  | layer {P Q R J : Type} {p : Driver I P Q R} {v : Tower I Q J} {s : ℕ} :
      s ≤ W → Receipt I K D Q → Controller L s p →
      Script I K D L W v → Script I K D L W (.layer p v)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Flow

