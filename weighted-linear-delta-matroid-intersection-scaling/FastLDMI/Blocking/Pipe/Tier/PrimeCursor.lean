import FastLDMI.Blocking.Pipe.Tier.PrimeConnect

/-! Walk the two stored lists once per reset. The level counter gives the depth. Tile and suffix equalities justify array views and are erased from the computation. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
open Flow
variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {A : I → I → K} {d : Arms.Dag.Order X}
    {w : Zone I X K} {rq : Room w.plan.slot} {q : Room d}
    {C E : Finset I} {D : Type}
namespace Supplied

open Station Hardware
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

variable {c : Seed I X K} {ss : List (Seed I X K)}
set_option synthInstance.maxSize 2200
def bottom (w : Zone I X K) {q : Room w.plan.slot} (a : Layout I q) (D : Type) :
    SectionBoard I X K D :=
  let d := enumerate w.plan.row w.sources
  let e := listen a w.matrix (sourceMeter (X:=X) a w.plan.row w.sources) (keep ..)
  ⟨.layer e.plain .ordinary .finish,
    ⟨(none,()),test1 + callWith 2 + d.cost + formNode 4 + produce 2⟩,fun x =>
      let r := replies (X:=X) w.plan.row w.sources x.1
      ⟨([],r.value),r.cost⟩⟩

theorem bottom_eq (w : Zone I X K) {q : Room w.plan.slot} (a : Layout I q)
    (D : Type) (A : I → I → K) (μ : List X) (L : Finset I) :
    bottom w a D = trackBoard w A μ D (.last L a) := rfl

inductive Cursor (w : Zone I X K) {q : Room w.plan.slot} (a : Layout I q)
    (A : I → I → K) (D : Type) :
    ℕ → Finset I → List (Finset I) → List (Seed I X K) → SectionBoard I X K D → Prop
  | done {L : Finset I} : Cursor w a A D 0 L [] [] (bottom w a D)
  | step {n : ℕ} {L H : Finset I} {hs : List (Finset I)} {e : Seed I X K}
      {es : List (Seed I X K)} {v : SectionBoard I X K D}
      (bound : n < q.interval) (tile : H = a.area.tile n)
      (suffix : L = a.area.remaining (n+1)) (flag : w.flag = true)
      (rest : Cursor w a A D n e.nextLive hs es v) :
      Cursor w a A D (n+1) L (H::hs) (e::es)
        (attach (w:=((w.atLive L).slab H)) (rq:=q) ⟨a,n,bound,tile,suffix,flag⟩ A e v)

theorem Cursor.unique {a : Layout I rq} {n : ℕ} {v u : SectionBoard I X K D}
    (h : Cursor w a A D n L hs ss v) (j : Cursor w a A D n L hs ss u) : v = u := by
  induction h generalizing u with
  | done => cases j;rfl
  | step _ _ _ _ _ ih =>
    cases j with
    | step _ _ _ _ r => cases ih r;rfl

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

