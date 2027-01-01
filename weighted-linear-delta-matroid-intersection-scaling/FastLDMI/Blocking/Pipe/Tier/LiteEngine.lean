import FastLDMI.Blocking.Pipe.Tier.LiteProtect

/-! A complete physical run has exactly the marked traffic bill, including each successful column transfer. -/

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

theorem train_ok (v : TrackList w rq L hs)
    (h : Cascade w.matrix w.sources w.plan μ w.ports cap L hs ln) :
    Scalar.Fits id (loom w μ L hs) (train w μ v) := by
  induction h with
  | bottom => cases v;exact .same _
  | @push L H hs d s u x ih =>
    cases v with
    | next b v => exact launch_ok b s.scheme (ih v)

theorem engine_ok (g : Pilot w rq hs)
    (h : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln) :
    Scalar.Fits id (stack w μ hs D) (engine μ g D) :=
  ((train_ok g.body h).common _ (0,none)).common _ none

theorem physical (g : Pilot w rq hs)
    (h : Cascade w.matrix w.sources w.plan μ w.ports cap w.live hs ln)
    (k : Test (lead w.flag w.matrix w.sources w.plan μ w.ports w.live hs w.stamp)
      bids win bill) : Test (engine μ g D) bids win bill :=
  engine_ok g h (stack_ok w h k (us:=bids) (by simp)) (by simp)

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

