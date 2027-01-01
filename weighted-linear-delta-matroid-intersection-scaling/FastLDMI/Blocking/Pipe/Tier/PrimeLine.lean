import FastLDMI.Blocking.Pipe.Tier.PrimeCursor

/-! The synchronized cursor produces exactly the erased board of the scalar hardware. The step consumes one mask and one matching seed, including the next live pointer. -/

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
theorem section_cast {R : Finset I} (k : L = R) (A : I → I → K) (μ : List X)
    (D : Type) (v : TrackList w rq L hs) :
    trackBoard w A μ D (k ▸ v : TrackList w rq R hs) = trackBoard w A μ D v := by
  subst R
  rfl

theorem rows_step (a : Layout I rq) (n : ℕ) :
    Bank.rows a.area.ordinary a.area.width (n+1) =
      a.area.tile n :: Bank.rows a.area.ordinary a.area.width n := rfl

theorem cursor_line (A : I → I → K) (μ : List X) (D : Type) (a : Layout I rq)
    (flag : w.flag = true) (n : ℕ) (k : n ≤ rq.interval) :
    Cursor w a A D n (a.area.remaining n) (Bank.rows a.area.ordinary a.area.width n)
      (expectedLine (use w 0) μ (a.area.remaining n) (Bank.rows a.area.ordinary a.area.width n))
      (trackBoard w A μ D (lineUp w a flag n k)) := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    rw [lineUp,track_step,section_cast,rows_step,expectedLine]
    let m := (w.atLive (a.area.remaining (n+1))).slab (a.area.tile n)
    have j := installed (w:=use m 0) rq μ
    rw [←j.attach_eq]
    apply Cursor.step k rfl rfl flag
    have e : (Seed.expected (((use w 0).atLive (a.area.remaining (n+1))).slab (a.area.tile n)) μ).nextLive =
        a.area.remaining (n+1) \ a.area.tile n := rfl
    rw [e,Domain.after a.valid n]
    exact ih (by omega)

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

