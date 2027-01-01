import FastLDMI.Blocking.Pipe.Tier.LitePulled

/-! The full mark at a source poll funds the corresponding terminal reply, including its storage in the replay queue. -/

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

namespace Station
variable {g₀ : Pilot w rq hs} {u₀ : TrackList w rq L hs}
   {lower : Assembly I (Mail X I K)}


variable {π : Ports X} {width quota : ℕ} {R₀ Z₀ : Finset I}
    {result : Journal X (Receiver X I K ln.Queue) I K}
    {ans₀ : Arrival X I K ln.Queue} {rs₀ : List (Arrival X I K ln.Queue)}
    {first last : ln.Queue} {out₀ out₁ : List (Reply I K)}
    {strip : Sheet lower.stack} {out : Ending D ln} {loads : List Census}
/-- Cost incurred when recording terminal input. The callback runs when
the row is accepted, before the next source poll. -/
def extra (o : Arms.Dag.Order I) (S : Finset I) : SourceEvent I X K → ℕ
  | .receive _ m =>
    callWith 4 + (sourceReply o S m.y m.x).cost + localOps 6 1 3 + push1
  | .send .. => 0

def sourceRate (q : Room d) := 520*(q.interval*q.term)

def unsettled (q : Room d) (u : Option (Mail X I K)) :=
  if u.isSome then sourceRate q else 0

theorem terminal_allow (a : Layout I q)
    {us : List (Mail X I K)} {ys : List Unit} {endAt : Option (Option (Mail X I K))}
    {events : List (SourceEvent I X K)} {state : Option (Mail X I K)}
    (h : Log (signal o S) state us ys win bill events endAt) :
    (events.map (extra o S)).sum + unsettled q state ≤ bill.full * sourceRate q := by
  induction h with
  | @wait s fn e =>
    cases s with
    | none => simp [unsettled]
    | some x => simp only [signal] at e;split at e <;> contradiction
  | @receive s fn x xs ys u a₀ events endAt e h ih =>
    cases s with
    | some x => simp only [signal] at e;split at e <;> contradiction
    | none =>
      cases e
      have t := sourceReply_cost a o S x.y x.x
      have p := Nat.mul_pos q.positive q.one
      simp only [List.map_cons,List.sum_cons,extra,localOps,unsettled,
        Option.isSome_some,Option.isSome_none,if_true,Bool.false_eq_true,if_false,
        Bill.join,Bill.tick,zero_add,sourceRate] at ih ⊢
      scalar_charges
  | @send s e t xs ys u a₀ events endAt v h ih =>
    cases s with
    | none => contradiction
    | some x =>
      rw [signal] at v
      split at v <;> cases v <;>
        simp only [List.map_cons,List.sum_cons,extra,unsettled,Option.isSome_some,
          Option.isSome_none,if_true,Bool.false_eq_true,if_false,Bill.join,Pulse.bill,
          Bool.toNat_true,zero_add,add_zero,add_mul,one_mul] at ih ⊢ <;> omega
  | @hit s e t y v m =>
    cases s with
    | none => contradiction
    | some x =>
      rw [signal] at v
      split at v <;> cases v <;> simp [extra,unsettled,Pulse.bill]

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

