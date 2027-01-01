import FastLDMI.Blocking.Pipe.Tier.LiteStationSync

/-! One-message control routines. Receipts use the inverse slot directory and stored invoice bits, prepared when each station is initialized. -/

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

def routine (p : Driver I P Q R)
    (poll : R → Result (Output I Q R)) (input : R → P → Result R)
    (g : ∀ s, (poll s).value = report p s)
    (e : ∀ {s f}, p s = .need f → ∀ x, (input s x).value = f x)
    (t : ∀ s, (poll s).cost ≤ 60000*W) (v : ∀ s x, (input s x).cost ≤ 60000*W) :
    Flow.Controller L₀ W p :=
  ⟨poll,input,g,e,fun {s _} _ => t s,v,
    fun {s y _} _ => (t s).trans (Nat.le_mul_of_pos_left _ (Flow.tick L₀ y))⟩

def receive (_ : Option P) (x : P) : Result (Option P) :=
  ⟨some x,localOps 1 1 2⟩

theorem receive_time (q : Room d) (s : Option P) (x : P) :
    (receive s x).cost ≤ 60000*q.term := by
  have := q.one
  simp only [receive,localOps];scalar_charges

def sendOne (f : P → Option I) (q : Room d) (n : ℕ) (g : n ≤ 40) :
    Flow.Controller q.interval q.term (prefetch f) :=
  routine _ (fun s => match s with
    | none => ⟨none,localOps 1 1 1⟩
    | some x => ⟨some (ink f x,none),callWith 1+n+localOps 4 1 10⟩)
    receive (by intro s;cases s <;> rfl)
    (by rintro (_|s) f h;cases h;exact fun _ => rfl;contradiction)
    (by
      have := q.one
      intro s;cases s <;> simp only [localOps] <;> scalar_charges)
    (receive_time q)

def invoiceTime := fields 5+4*test1+2*fetch1+produce 1

def preLeft (w : Zone I X K) (q : Room d) :=
  sendOne (preA (K:=K) w.plan w.T) q invoiceTime (by decide)

def preRight (w : Zone I X K) (q : Room d) :=
  sendOne (preB (K:=K) w.plan w.T) q invoiceTime (by decide)

def postLeft (w : Zone I X K) (q : Room d) :
    Flow.Controller q.interval q.term (atLeft w) :=
  sendOne (postA (K:=K) w.plan w.T) q invoiceTime (by decide)

def release (b : Stage w rq) : Flow.Controller rq.interval rq.term (handOver w) :=
  routine _ (fun s => match s with
    | none => ⟨none,localOps 1 1 1⟩
    | some x => ⟨some (ink (postB w.plan w.T) x,none),invoiceTime+localOps 5 1 10⟩)
    (fun _ x =>
      let z := b.wipe w.H x.x
      ⟨some {x with x := z.value},localOps 8 0 8+callWith 3+z.cost⟩)
    (by intro s;cases s <;> rfl)
    (by
      rintro (_|s) f h
      · cases h
        intro x
        simp only [b.wipe_ok Subset.rfl,resolve]
      contradiction)
    (by
      have := rq.one
      intro s;cases s <;> simp only [invoiceTime,localOps] <;> scalar_charges)
    (by
      intro s x
      have := b.wipe_cost w.H x.x
      have := rq.one
      simp only [localOps];scalar_charges)

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

