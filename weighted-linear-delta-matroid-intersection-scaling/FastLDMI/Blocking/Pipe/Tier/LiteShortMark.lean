import FastLDMI.Blocking.Pipe.Tier.LiteSensorOK

/-! Each instruction issues at most one stroke. This is a local bound independent of the length of the open continuation. -/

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

theorem render_one (b : Stage w rq) (u : Locker rq I K) (cold : X → Option I)
    (ps : (List (Option I))) (g : (Gear I X K)) {r : Result (Parcel rq I K)} (h : Parcel.render b u cold ps g = some r) :
    r.value.record.length ≤ 1 := by
  cases g <;> simp only [Parcel.render] at h <;> cases h
  · simp only [Parcel.choose]
    split_ifs <;> exact le_rfl
  · simp only [Parcel.branch]
    split
    · exact le_rfl
    simp only [Parcel.sideFork]
    split <;> exact le_rfl
  · simp only [Parcel.bottom]
    split
    · exact le_rfl
    simp only [Parcel.low]
    split <;> exact le_rfl
  · simp only [Parcel.flat]
    split <;> exact le_rfl
  · simp only [Parcel.walk]
    split <;> exact le_rfl
  · rename_i _ _ _ v
    cases v <;> exact Nat.zero_le _
  · exact Nat.zero_le _
  rename_i _ v _
  cases v <;> exact Nat.zero_le _

theorem deposit_one (u : Locker q I K) (cold : X → Option I)
    (ps : (List (Option I))) (g : (Gear I X K)) (T : Finset I) (z : (Shipment I X K)) :
    (Parcel.deposit T u cold ps z g).value.record.length ≤ 1 := by
  cases g with
  | idle =>
    simp only [Parcel.deposit]
    cases z.1 with
    | item => exact le_rfl
    | _ => exact Nat.zero_le _
  | _ => exact Nat.zero_le _

theorem one_mark (b : Stage w rq) (e : Station.NodeEvent rq I K) :
    (Station.mark b e).length ≤ 1 := by
  cases e with
  | receive s z => exact deposit_one s.locker _ _ _ _ _
  | send s e =>
    simp only [Station.mark,Station.outbound]
    split
    · exact Nat.zero_le _
    next h => exact render_one (Station.granted b s.stock) s.locker s.cold s.pending s.gear h


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

