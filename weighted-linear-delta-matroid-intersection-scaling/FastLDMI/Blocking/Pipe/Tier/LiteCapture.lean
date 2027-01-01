import FastLDMI.Blocking.Pipe.Tier.LitePackedRow

/-! Recover terminal replies and the sequence of local strokes. Each projection depends on the current event alone. -/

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
def terminal (o : Arms.Dag.Order I) (S : Finset I) :
    SourceEvent I X K → Option (Reply I K)
  | .receive _ m => some (sourceReply o S m.y m.x).value
  | .send .. => none

theorem terminal_list (o : Arms.Dag.Order I) (S : Finset I) (es : List (SourceEvent I X K)) :
    es.filterMap (terminal o S) = sourceQueue o S (es.filterMap inputOf) := by
  induction es with
  | nil => rfl
  | cons v es ih => cases v <;> simp [terminal,sourceQueue,inputOf,sourceReply_value] at ih ⊢ <;> exact ih

theorem initialized (o : Arms.Dag.Order I) (S : Finset I) (es : List (SourceEvent I X K))
    (r : Reply I K) (h : r ∈ es.filterMap (terminal o S)) : seedAnswer r := by
  rw [terminal_list,sourceQueue] at h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp h
  simp only [source];split
  · rfl
  split <;> simp only [leaders] <;> split <;> first | rfl | trivial

abbrev Record (I X K : Type) := List (Slip I X K) × List (Reply I K)

def capture (w : Zone I X K) {q : Room w.plan.slot} (μ : List X) :
    {L : Finset I} → {hs : List (Finset I)} → (v : TrackList w q L hs) →
    Sheet (train w μ v).stack → Record I X K
  | _,_,.last _ _,s => ([],s.1.1.filterMap (terminal w.plan.row w.sources))
  | _,_,.next b v,s =>
    let z := portion b μ (train w μ v) s
    let u := capture w μ v z.2
    (z.1::u.1,u.2)

def saved (μ : List X) (g : Pilot w rq hs) (D : Type)
    (s : Sheet (engine μ g D).stack) : Compact I X K :=
  let k := capture w μ g.body s.2.2
  ⟨s.2.1.1.filterMap present,k.1,k.2⟩

def Narrow (w : Zone I X K) {q : Room w.plan.slot} (μ : List X)
    {L : Finset I} {hs : List (Finset I)} (v : TrackList w q L hs)
    (s : Sheet (train w μ v).stack) :=
  let u := capture w μ v s
  (u.1.map Slip.cost).sum + u.2.length ≤ Sheet.weight (train w μ v).stack s

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

