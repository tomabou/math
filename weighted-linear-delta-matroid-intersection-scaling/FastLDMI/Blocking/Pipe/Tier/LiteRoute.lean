import FastLDMI.Blocking.Pipe.Tier.LiteDebits

/-! Choose the cutoff, retain the final response cache, then pull that prefix deterministically using the compiled physical line. -/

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
abbrev Artifact (D I X K : Type) := Result (Decision I D × Compact I X K)

/-- The decision's final cache pays all full column reads in replay. -/
def Secured (μ : List X) (g : Pilot w rq hs) (m : Inbox I K) (bs : List (Bid D I K))
    (win : Bool) (y : Result (Compact I X K)) : Prop :=
  ∃ b s, Scalar.Causal (engine μ g D).stack (engine μ g D).init bs win b s ∧
    holds g.base w.matrix m b.columns ∧ y = writeOut μ g D s

theorem Secured.unique {m : Inbox I K} {x y : Result (Compact I X K)}
    (a : Secured μ g₀ m bids win x) (b : Secured μ g₀ m bids win y) : x = y := by
  obtain ⟨_,_,a,_,rfl⟩ := a
  obtain ⟨_,_,b,_,rfl⟩ := b
  rw [(a.unique b (.id ..)).2.2]

def receiptCost := localOps 16 4 13 + 5*callWith 5 + produce 2

def complete (μ : List X) (g : Pilot w rq hs) (bs : List (Bid D I K))
    (u : Result (Decision I D)) (v : Result (Compact I X K)) : Artifact D I X K :=
  let n := boot μ g D
  let a := account μ g u.value.record
  let x := copyBefore u.value.position bs
  ⟨(u.value,v.value),u.cost+a.cost+x.cost+n.cost+v.cost+receiptCost⟩

def Produce (μ : List X) (g : Pilot w rq hs) (storage limit : ℕ)
    (bs : List (Bid D I K)) (z : Artifact D I X K) :=
  let u := search μ g storage limit bs
  let a := account μ g u.value.record
  let x := copyBefore u.value.position bs
  ∃ y, Secured μ g a.value x.value u.value.answer y ∧ z = complete μ g bs u y

theorem Produce.unique {x y : Artifact D I X K}
    (a : Produce μ g₀ cap limit bids x) (b : Produce μ g₀ cap limit bids y) : x = y := by
  obtain ⟨_,h,rfl⟩ := a
  obtain ⟨_,k,rfl⟩ := b
  rw [h.unique k]

def computation (w : Zone I X K) (rq : Room w.plan.slot) (n depth limit gas : ℕ)
    (b : Spool.Bill I) :=
  forwardWork rq.term w.dia.len n depth limit gas + 4*arith1 +
    (5 + searches n * trialBudget w rq depth limit gas) +
    (14*n + 5) + (depth+1)*(1600*cells w) +
    playbackBudget rq.term depth (Flow.units rq.interval b) + receiptCost

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

