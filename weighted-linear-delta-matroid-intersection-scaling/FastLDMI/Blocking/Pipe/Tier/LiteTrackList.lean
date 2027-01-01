import FastLDMI.Blocking.Pipe.Tier.LiteSink

/-! A fixed chain of stage parameters. Recursion consumes the high-to-low slab list produced during initialization. -/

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

inductive TrackList (w : Zone I X K) (q : Room w.plan.slot) :
    Finset I → List (Finset I) → Type where
  | last (L : Finset I) (a : Layout I q) : TrackList w q L []
  | next {L H : Finset I} {hs : List (Finset I)}
      (b : Stage ((w.atLive L).slab H) q) (u : TrackList w q (L \ H) hs) :
      TrackList w q L (H::hs)

def lineUp (w : Zone I X K) {q : Room w.plan.slot} (a : Layout I q)
    (e : w.flag = true) : (n : ℕ) → n ≤ q.interval →
    TrackList w q (a.area.remaining n) (Bank.rows a.area.ordinary a.area.width n)
  | 0,_ => .last _ a
  | n+1,h =>
    let v : Stage ((w.atLive (a.area.remaining (n+1))).slab (a.area.tile n)) q :=
      ⟨a,n,h,rfl,rfl,e⟩
    .next v ((Domain.after a.valid n).symm ▸ lineUp w a e n (by omega))

structure Pilot (w : Zone I X K) (q : Room w.plan.slot) (hs : List (Finset I)) where
  base : Layout I q
  live : w.live = base.area.live
  body : TrackList w q w.live hs

def assemble (a : Layout I rq) (h : w.live = a.area.live) (e : w.flag = true) :
    Pilot w rq (Bank.rows a.area.ordinary a.area.width rq.interval) := by
  refine ⟨a,h,?_⟩
  have k : a.area.remaining rq.interval = w.live := by
    rw [←a.levels,Domain.before a.valid,h]
  exact k ▸ lineUp w a e rq.interval le_rfl

namespace Station

def launch (b : Stage w rq) (μ : List X) (lower : Assembly I (Mail X I K)) :=
  mount (unpack w.ports w.plan w.sources w.live) none
    (mount (Sensor.device w rq).driver (Sensor.start rq w.H w.plan.base K).value
      (deliver (preA w.plan w.T) (preB w.plan w.T)
        (mount (device b).driver (start w rq μ).value
          (mount (atLeft w) none (mount (handOver w) none lower)))))

def train (w : Zone I X K) {q : Room w.plan.slot} (μ : List X) :
    {L : Finset I} → {hs : List (Finset I)} → TrackList w q L hs → Assembly I (Mail X I K)
  | _,_,.last _ _ => sink w.plan.row w.sources
  | _,_,.next b u => launch b μ (train w μ u)

def engine (μ : List X) (g : Pilot w rq hs) (D : Type) :=
  mount (terminalStream I K D) none
    (mount (openPair w.plan.row w.live w.stamp) (0,none) (train w μ g.body))

theorem trainDepth (w : Zone I X K) {q : Room w.plan.slot} (μ : List X) (g : TrackList w q L hs) :
    (train w μ g).clock = 7*hs.length+1 := by
  induction g with
  | last => rfl
  | @next _ _ hs b d ih =>
    change (train w μ d).clock + 7 = _
    rw [ih,List.length_cons];omega

theorem clock (μ : List X) (g : Pilot w rq hs) (D : Type) :
    (engine μ g D).clock = 7*hs.length+3 := by
  change (train w μ g.body).clock + 2 = _
  rw [trainDepth]

end Station

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

