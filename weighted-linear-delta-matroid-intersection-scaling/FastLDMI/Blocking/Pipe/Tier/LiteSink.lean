import FastLDMI.Blocking.Pipe.Tier.LiteSourceReader

/-! Use the marked full-row allowance when reporting the source outcome. A wait costs only the ordinary polling operations. -/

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

def finishSource (o : Arms.Dag.Order I) (S : Finset I) :
    Option (Mail X I K) → Result (Output I Unit (Option (Mail X I K)))
  | none => ⟨none,localOps 1 1 1⟩
  | some j =>
    let r := sourceReply o S j.y j.x
    let m := if wins r.value then some () else none
    ⟨some (⟨m,none,true⟩,none),callWith 4+r.cost+localOps 12 3 12+push1⟩

def sourceMeter (a : Layout I q) (o : Arms.Dag.Order I) (S : Finset I) :
    Flow.Controller q.interval q.term (signal (X:=X) (K:=K) o S) where
  look := finishSource o S
  read := receive
  look_eq := by
    intro s;cases s with
    | none => rfl
    | some j =>
      simp only [report,signal,finishSource,sourceReply_value]
      split <;> rfl
  read_eq := by
    rintro (_|j) f h
    · cases h;exact fun _ => rfl
    rw [signal] at h;split at h <;> contradiction
  poll_cost := by
    rintro (_|j) f h
    · have := q.one;simp only [finishSource,localOps];scalar_charges
    rw [signal] at h;split at h <;> contradiction
  read_cost := receive_time q
  send_cost := by
    rintro (_|j) e r h
    · contradiction
    have u := sourceReply_cost a o S j.y j.x
    have := q.one
    rw [signal] at h
    split at h <;> cases h <;>
      simp only [Flow.units,Pulse.bill,Bool.toNat_true,mul_one,Nat.add_mul,one_mul,
        finishSource,localOps] <;>
      rw [←mul_assoc, mul_comm q.interval (60000:ℕ),mul_assoc] <;> scalar_charges

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

