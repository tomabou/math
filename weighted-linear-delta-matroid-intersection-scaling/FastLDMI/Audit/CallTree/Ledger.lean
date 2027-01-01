import FastLDMI.Audit.CallTree.Limits

/-! # Splitting the actual action list into disjoint charge sources -/

namespace FastLDMI.CallTree
open Numeric.Machine Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3000
variable {A B C : Type} {r : Action A}


inductive Simple where
  | reduction (e : LDMI.Event)
  | digit (o : Scaling.DigitSteps.Op)
  | control (e : Steps.Event)

structure Job where
  source : Type
  target : Type
  op : Scaling.Task source target
  arg : source
  effect : Paid op arg

def Job.ticks (j : Job) := j.effect.ticks

abbrev Payment := Σ U : Type, Pulse U

def simple : Piece → Option Simple
  | .reduction e => some (.reduction e)
  | .digit o => some (.digit o)
  | .step e => some (.control e)
  | _ => none

def payment : Piece → Option Payment
  | .calc q => some ⟨_,q⟩
  | _ => none

def job : Piece → Option Job
  | .task op x p => some ⟨_,_,op,x,p⟩
  | _ => none

def units (l : List Piece) := l.filterMap simple
def pulses (l : List Piece) := l.filterMap payment
def jobs (l : List Piece) := l.filterMap job

def paymentTotal (l : List Piece) := ((pulses l).map (fun p => p.2.time)).sum
def jobTotal (l : List Piece) := ((jobs l).map Job.ticks).sum

theorem partition (l : List Piece) :
    l.length = (units l).length + (pulses l).length + (jobs l).length := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e <;> simp only [units,pulses,jobs,List.filterMap_cons,simple,payment,job,
      List.length_cons] at * <;> omega

theorem ledger (l : List Piece) :
    duration l = (units l).length + paymentTotal l + jobTotal l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e <;> simp only [duration,units,paymentTotal,jobTotal,pulses,jobs,
      List.filterMap_cons,simple,payment,job,List.map_cons,List.sum_cons,
      List.length_cons,Job.ticks,Piece.ticks] at * <;> omega

theorem jobs_count (l : List Piece) : (jobs l).length = uses l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    cases e <;> simp only [jobs,List.filterMap_cons,job,List.length_cons,uses,
      List.map_cons,List.sum_cons,Piece.invocations] at * <;> omega

end
end FastLDMI.CallTree
