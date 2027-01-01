import FastLDMI.Audit.MutableLease.Series

/-! # Return the reply list from the actual edits and restore missing entries -/

open LDMI
namespace FastLDMI.Audit.MutableLease
open Blocking.Route Blocking.Route.Pipe Blocking.Route.Pipe.Memo
  Blocking.Route.Pipe.Memo.Conveyor Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Control Steps EpochAudit
noncomputable section

set_option maxHeartbeats 190000
set_option maxRecDepth 2600
set_option synthInstance.maxSize 2300

variable {I X K D A : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    [Fintype I] [Fintype X] {w : Zone I X K} {L clear : Finset I}
    {r : LocalData I K} {M : I → I → K} {hs : List (Finset I)}
    {d : Digest I X K} {doc : Dossier I X K} {rs : List (Reply I K)}
    {ps : List (PacketLog I X K)}
local notation "Packets" => List (PacketLog I X K)
local notation "Replies" => List (Reply I K)


def emit (r : LocalData I K) (M : I → I → K) (w : Zone I X K) (d : Digest I X K)
    (ps : Packets) : Account I X K Replies :=
  let a := ReplayMarks.collectLoop r M w d.2
  let u := Passage.mk w ps
  let b := u.body
  let c := restoreMissing d.1 b.value
  ⟨c.value,fields 2+callWith 2+a.cost+fields 2+callWith 3+b.rest+callWith 2+c.cost+produce 1,[u]⟩

theorem emit_valid (e : clear = ∅)
    (h : Reading (ReplayMarks.collectLoop r M w d.2).value rs ps) :
    (emit r M w d ps).Valid clear := by
  intro u b
  obtain rfl := List.mem_singleton.mp b
  exact Passage.certified e _ h.valid

theorem emit_total (e : clear = ∅)
    (h : Reading (ReplayMarks.collectLoop r M w d.2).value rs ps) :
    (emit r M w d ps).total clear = ReplayMarks.step r M w d ps := by
  have a : Passage.Verified clear ⟨w,ps⟩ :=
    Passage.certified e ⟨w,ps⟩ h.valid
  have v := a.2.result
  have t := a.2.exactTime
  dsimp only at t v
  simp only [Account.total,Account.charge,Passage.charge,emit,ReplayMarks.step,List.map_cons,
    List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,v]
  congr 1
  omega

def both (t u : Account I X K Replies) : Account I X K Replies :=
  let f := liftLower t.fixed u.fixed
  ⟨f.value,f.cost,t.layers ++ u.layers⟩

theorem both_total (clear : Finset I) (t u : Account I X K Replies) :
    (both t u).total clear = liftLower (t.total clear) (u.total clear) := by
  simp only [both,liftLower,Account.fixed,Account.total,Account.charge,List.map_append,
    List.sum_append]
  congr 1
  omega

theorem both_valid {t u : Account I X K Replies} (a : t.Valid clear) (b : u.Valid clear) :
    (both t u).Valid clear := by
  intro c h
  exact (List.mem_append.mp h).elim (a c) (b c)

end
end FastLDMI.Audit.MutableLease
