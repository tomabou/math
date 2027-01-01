import FastLDMI.Blocking.Pipe.Tier.LiteBidReader

/-! Unpacking a message uses support bits for the still-live row prefix and the public-name flags for the current layer. -/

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

def repost (w : Zone I X K) (m : (Mail X I K)) : Result (Packet I X K) :=
  let a := match m.tag with
    | some a => w.ports.rename w.plan w.T a
    | none => w.ports.serial (min m.number w.dex.len)
  let b := w.ports.rename w.plan w.T m.anchor
  ⟨⟨a,b,m.x,m.y⟩,localOps 15 5 5+arith1⟩

theorem repost_value (w : Zone I X K) (m : (Mail X I K)) :
    (repost w m).value = m.pack w.ports w.plan w.T := by
  simp only [repost,w.clipped_serial,Mail.pack,Mail.left]
  cases m.tag <;> rfl

def acceptMail (b : Stage w rq) : Option (Mail X I K) → Result (Output I (Packet I X K) (Option (Mail X I K)))
  | none => ⟨none,localOps 1 1 1⟩
  | some m =>
    let z := b.support m.x
    let t := repost w m
    let e := if z.value = false then pause else Pulse.mk (some t.value) none false
    ⟨some (e,none),callWith 2+z.cost+callWith 2+t.cost+localOps 7 2 10⟩

theorem acceptMail_value (b : Stage w rq) (s : Option (Mail X I K)) :
    (acceptMail b s).value = report (unpack w.ports w.plan w.sources w.live) s := by
  cases s with
  | none => rfl
  | some m =>
    simp only [acceptMail,b.support_ok,repost_value,report,unpack]
    split <;> rfl

theorem acceptMail_cost (b : Stage w rq) (s : Option (Mail X I K)) :
    (acceptMail b s).cost ≤ 60000*rq.term := by
  have := rq.one
  cases s with
  | none => simp only [acceptMail,localOps];scalar_charges
  | some m =>
    have := b.support_cost m.x
    simp only [acceptMail,repost,localOps]
    scalar_charges

def reader (b : Stage w rq) :
    Flow.Controller rq.interval rq.term (unpack (K:=K) w.ports w.plan w.sources w.live) :=
  routine _ (acceptMail b) receive (acceptMail_value b)
    (by
      rintro (_|j) f h
      · cases h;exact fun _ => rfl
      rw [unpack] at h;split at h <;> contradiction)
    (acceptMail_cost b) (receive_time rq)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

