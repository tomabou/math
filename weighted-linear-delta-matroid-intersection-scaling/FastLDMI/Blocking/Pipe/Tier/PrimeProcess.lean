import FastLDMI.Blocking.Pipe.Tier.PrimeSearch

/-! Compose record consumption with the charged prefix search and replay. The metered artifact and backend result are preserved together. -/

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
def Process (w : Zone I X K) {q : Room w.plan.slot} (a : Layout I q)
    (h : w.live = a.area.live) (A : I → I → K)
    (ms : List (Finset I)) (ss : List (Seed I X K))
    (p : Hardware.Backend I K D) (storage limit : ℕ) (xs : List (Bid D I K))
    (z : Artifact D I X K) (r : Result (List p.port.Table)) :=
  ∃ v, Cursor w a A D q.interval w.live ms ss v ∧
    Run w.dia q.interval ms (surround w a h q.interval v) p storage limit xs z r

theorem process_iff (a : Layout I rq) (h : w.live = a.area.live) (e : w.flag = true)
    (A : I → I → K) (μ : List X) (ms : List (Finset I)) (ss : List (Seed I X K))
    (m : ms = Bank.rows a.area.ordinary a.area.width rq.interval)
    (s : ss = expectedLine (use w 0) μ w.live ms)
    (p : Hardware.Backend I K D) (storage limit : ℕ) (xs : List (Bid D I K))
    (z : Artifact D I X K) (r : Result (List p.port.Table)) :
    Process w a h A ms ss p storage limit xs z r ↔
      Hardware.Session A μ (assemble a h e) p storage limit xs z r := by
  subst ss ms
  let g := assemble (w:=w) (rq:=rq) a h e
  have c := assembly_cursor A μ D a h e
  have t : surround w a h rq.interval (trackBoard w A μ D g.body) = fullBoard A μ g D := by
    have f := full_eq A μ D g
    rw [Bank.rows_length] at f
    exact f
  rw [←run_iff,← t]
  constructor
  · rintro ⟨v,i,y⟩
    rw [i.unique c] at y
    exact y
  · exact fun y => ⟨_,c,y⟩

end Supplied

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

