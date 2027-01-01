import FastLDMI.Blocking.Pipe.Tier.LiteWakeReady

/-! Reading the terminal notes requires evaluating exactly one source reply per input note. Empty notifications cost no callback. -/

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
namespace Hardware

open Station
variable {L H T : Finset I} {hs : List (Finset I)} {μ : List X}
    {s : Domain I}
variable {cap : ℕ} {ln : Memo.Link X I K}

def replies (o : Arms.Dag.Order I) (S : Finset I) :
    List (Mail X I K) → Result (List (Reply I K))
  | [] => ⟨[],0⟩
  | m::ms =>
    let r := sourceReply o S m.y m.x
    let t := replies o S ms
    ⟨r.value :: t.value,callWith 4+r.cost+localOps 6 1 3+push1+t.cost⟩

theorem flags_match {P Q R : Type} (a : List (StageEvent I P Q R)) :
    a.flatMap (flags ..).note = a.filterMap present := by
  induction a with
  | nil => rfl
  | cons e a ih => cases e <;> simp [Recorder.note,flags,present] at ih ⊢ <;> exact ih

theorem keep_match (o : Arms.Dag.Order I) (S : Finset I)
    (a : List (SourceEvent I X K)) :
    replies o S (X:=X) (a.flatMap (keep ..).note) =
      ⟨a.filterMap (terminal o S),(a.map (extra o S)).sum⟩ := by
  induction a with
  | nil => rfl
  | cons e a ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,List.filterMap_cons]
    cases e <;> simp only [Recorder.note,keep,Option.toList_some,Option.toList_none,
      List.cons_append,List.nil_append,terminal,extra,Nat.zero_add]
    · rw [replies]
      simp only [keep] at ih
      simp only [ih]
    · exact ih


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

