import FastLDMI.Blocking.Pipe.Tier.LiteTrackList

/-! At terminal receipt, the delivered pair is packed once. Row handles are canonical for the domain of the line. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

variable [Fintype I] [Fintype X] {w : Zone I X K}
    {q : Room d} {s : Domain I} {D P Q R J : Type}
    {p : Driver I P Q R} {st : R} {g : P → R} {r : R} {ep : Pulse I Q}

open Flow
variable {rq : Room w.plan.slot} {limit W depth L₀ W₀ : ℕ}
    {σ : ℕ → X} {z : Layout I q} {μ : List X} {hs : List (Finset I)}
    {bill : Spool.Bill I} {xs : List P} {ys : List Q} {win : Bool}
    {ln : Memo.Link X I K} {cap : ℕ} {bids : List (Bid D I K)}

theorem Layout.pack_time (a : Layout I q) (o : Arms.Dag.Order I) (x : I → K) :
    (Row.pack o a.area x).cost ≤ 150*(q.interval*q.term) := by
  have v := Row.pack_cost o a.area x
  have t := a.blend o
  simp only [Row.fullCost] at t
  omega

def dispatchBid (a : Layout I q) (o : Arms.Dag.Order I) :
    Option (Bid D I K) → Result (Output I (Bid D I K) (Option (Bid D I K)))
  | none => ⟨none,localOps 1 1 1⟩
  | some b =>
    let x := Row.pack o a.area b.x
    let y := Row.pack o a.area b.y
    let r : Bid D I K := ⟨b.token,Row.read a.area x.value,Row.read a.area y.value⟩
    ⟨some (⟨some r,none,true⟩,none),localOps 7 3 16 + 2*callWith 3 + x.cost + y.cost⟩

def bidsMeter (D : Type) (a : Layout I q) (o : Arms.Dag.Order I) :
    Flow.Controller q.interval q.term (terminalStream I K D) where
  look := dispatchBid a o
  read := receive
  look_eq := by
    intro s;cases s with
    | none => rfl
    | some b =>
      simp only [dispatchBid,Row.pack_eq a.valid,Row.read_ok a.valid];rfl
  read_eq := by
    rintro (_|s) f h
    · cases h;exact fun _ => rfl
    contradiction
  poll_cost := by
    rintro (_|s) f h
    · have := q.one;simp only [dispatchBid,localOps];scalar_charges
    contradiction
  read_cost := receive_time q
  send_cost := by
    rintro (_|b) e r h
    · contradiction
    cases h
    have tx := a.pack_time o b.x
    have ty := a.pack_time o b.y
    have := q.one
    simp only [Flow.units,Pulse.bill,Bool.toNat_true,mul_one,Nat.add_mul,one_mul,
      dispatchBid,localOps]
    rw [←mul_assoc, mul_comm q.interval (60000:ℕ),mul_assoc]
    scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

