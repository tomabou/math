import FastLDMI.Blocking.Pipe.Tier.LiteSearch
import FastLDMI.Blocking.Pipe.Tier.LiteCompact

/-! Every saved fork comes from the active slab, including forks arising after guarded input. -/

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

def LocalSplits (T : Finset I) (es : List (Stroke I X K)) :=
  ∀ f, Stroke.split f ∈ es → f.k ∈ T

theorem noReceive (s : Physical I X K) (z : (Shipment I X K)) :
    LocalSplits w.T (paidMark w (.receive s z)) := by
  intro f h
  simp only [paidMark,takeIn] at h
  split at h <;> simp at h

theorem kit {v : (Cursor I X K)} (h : Care w.plan w.T w.matrix v)
    (ps : List (Option I)) (e : w.H ⊆ w.T) :
    LocalSplits w.T (paidStroke w ps v) := by
  intro f m
  cases v <;> simp only [paidStroke,giveOut,List.mem_singleton,List.not_mem_nil] at m
  all_goals try contradiction
  · rename_i p t k
    have a := e h.2.2.2
    obtain rfl := Stroke.split.inj m
    cases p.face with
    | root => exact a
    | inner => simp only [splitOut,sideData];split <;> exact a
  · rename_i p t
    cases f' : p.face <;> simp only [f',wipeOut] at m
    · contradiction
    split at m <;> contradiction

theorem noSend {s : Physical I X K}
    (h : LocalDesk w s) (e : w.H ⊆ w.T) (j : Pulse I (Mail X I K)) :
    LocalSplits w.T (paidMark w (.send s j)) :=
  kit (w:=w.granted s.1.1) h s.2.2 e

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

