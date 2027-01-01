import FastLDMI.Blocking.Pipe.Tier.LiteCable

/-! Concrete one-step implementations. A step can consult only the cache M of settled rows. New requests affect E while C remains fixed up to the next checkpoint. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
open Flow
noncomputable section

variable {I K D P Q R J : Type} [Fintype I] [LinearOrder I] [Field K] [DecidableEq K]
   {L₀ W₀ W cap n m t u : ℕ} {p : Driver I P Q R} {s : R} {g : P → R}
   {cache cache' : Finset I} {xs us : List P} {ys zs : List Q}
   {win hard : Bool} {bill : Spool.Bill I} {e₀ : Pulse I Q} {recpt : Receipt I K D Q}
   {r : R} {v₀ : Q} {d₀ : P}
   {a b c₀ cost fuel n₀ : ℕ} {v : Tower I Q J} {τ : Tower I P R}

variable {X T U Z : Type} {C E C₁ E₁ : Finset I}
    {code : Flow.Controller L₀ W₀ p} {mat : I → I → K} {area : Domain I}
    {inbox : Station.Inbox I K}

structure Chip (I K : Type) [LinearOrder I] [Field K] (α : Cable I P) (β : Cable I Q) where
  State : Type
  Note : Type
  bank : State → ℕ
  poll : Station.Inbox I K → State → Result (Output I β.Wire State × List Note)
  take : Station.Inbox I K → State → α.Wire → Result (State × List Note)

variable {α : Cable I P} {β : Cable I Q}

structure Realizes (area : Domain I) (A : I → I → K)
    (c : Flow.Controller L₀ W₀ p) (u : Chip I K α β) where
  mark : StageEvent I P Q R → List u.Note
  valid : Finset I → Finset I → R → u.State → Prop
  grow : ∀ {C E C' E' s y}, C ⊆ C' → E ⊆ E' → valid C E s y → valid C' E' s y
  wait : ∀ {C E M s y g}, C ⊆ E → Loaded area A M C → valid C E s y → p s = .need g →
    u.poll M y = ⟨(none,[]),(c.look s).cost⟩
  need : ∀ {C E M s y g x z}, C ⊆ E → Loaded area A M C → valid C E s y →
    p s = .need g → α.rel C x z →
    let a := u.take M y z
    valid C E (g x) a.value.1 ∧ a.value.2 = mark (.receive s x) ∧
      a.cost = (c.read s x).cost ∧ Credit.Covers (u.bank y) (u.bank a.value.1) a.cost
  give : ∀ {C E M s y e t}, C ⊆ E → Loaded area A M C → valid C E s y →
    p s = .give e t →
    ∃ f z,
      u.poll M y = ⟨(some (f,z),mark (.send s e)),(c.look s).cost⟩ ∧
      β.aligned (e.bill.stock E) e f ∧ valid C (e.bill.stock E) t z ∧
      Credit.Covers (u.bank y) (u.bank z) (c.look s).cost
  one : ∀ e, (mark e).length ≤ 1

structure Ticketing (β : Cable I Q) (u : Receipt I K D Q)
    (v : Receipt I K D β.Wire) : Prop where
  same : ∀ {C p z}, β.aligned C p z → u.issue p = v.issue z ∧ u.time p = v.time z

theorem ticketed (β : Cable I Q) :
    Ticketing (K:=K) (D:=D) β .ordinary .ordinary :=
  ⟨fun _ => ⟨rfl,rfl⟩⟩

theorem ticketPair :
    Ticketing (Cable.bare I (Bid D I K)) (.pair (D:=D) (K:=K)) .pair :=
  ⟨fun h => by rw [Cable.transparent h];exact ⟨rfl,rfl⟩⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

