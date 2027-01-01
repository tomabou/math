import FastLDMI.Blocking.Pipe.Tier.LiteChip

/-! A physical checkpoint. The inbox argument is immutable throughout the burst. Each state-consuming action settles its own directory difference. -/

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

variable {α : Cable I P} {β : Cable I Q} {dev : Chip I K α β}
    {hw : Realizes area mat code dev} {label : Receipt I K D β.Wire}
    {x y z : dev.State} {as' bs' : List α.Wire} {cs' : List β.Wire}
    {f₀ : Pulse I β.Wire}

/-- Space in each dispatch for constant-time pointer resolution,
releasing the wire metadata, collecting the record and settling
the two balance counters. -/
def dispatchTime := 160

def runBurst (L : ℕ) (u : Chip I K α β) (rec : Receipt I K D β.Wire)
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
        let k := Credit.settled (u.bank s) (u.bank b.value.1) b.cost
        let t := runBurst L u rec M n E b.value.1 ys
        ⟨t.value,v+a.cost+takeTime+dispatchTime+k+t.cost⟩
    | some (e,y) =>
      let t := runBurst L u rec M (n+1-checkout L E e) (register E e.column) y xs
      let k := Credit.settled (u.bank s) (u.bank y) a.cost
      ⟨t.value.post rec E e,v+k+giveTime+checkTime E e+rec.time e+messageTime e.message+t.cost⟩
termination_by n _ _ _ => n
decreasing_by
  · omega
  · simp only [checkout];split_ifs <;> omega

structure BurstFit (hw : Realizes area mat code dev) (C E : Finset I) (x : dev.State)
    (d : Result (Delivery I D P Q R)) (t : Result (Delivery I D α.Wire β.Wire dev.State)) : Prop where
  grows : E ⊆ d.value.cache
  state : hw.valid C d.value.cache d.value.state t.value.state
  cache : d.value.cache = t.value.cache
  hard : d.value.hard = t.value.hard
  request : d.value.request = t.value.request
  rest : α.bundle C d.value.rest t.value.rest
  sent : β.bundle d.value.cache d.value.sent t.value.sent
  price : t.cost + dev.bank t.value.state ≤ 128*d.cost + dev.bank x

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Hardware

