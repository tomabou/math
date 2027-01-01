import FastLDMI.Blocking.Pipe.Tier.LiteSensorLine

/-! Every new front state inherits its own directory's credit. Inputs are already warm unpacked packets. -/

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

def front_ok (b : Stage w rq) (h : block w.H A = w.diag) :
    Realizes b.area w.matrix ((Sensor.device w rq).controller (Sensor.rated b)) (front w rq A) where
  mark _ := []
  valid _ _ := Eq
  grow _ _ a := a
  wait := by
    rintro C E M s _ g _ _ rfl t
    simp only [front_poll h, (Device.request t).1]
    rfl
  need := by
    rintro C E M s _ g x _ _ _ rfl t rfl
    exact ⟨((Device.request t).2 x).symm,rfl,rfl,
      Credit.receive _ _ (Credit.charged_sensor w rq) s x⟩
  give := by
    rintro C E M s _ e r _ _ rfl t
    refine ⟨e,r,?_,aligned_front t,rfl,Credit.transfer _ _ (Credit.charged_sensor w rq) t⟩
    simp only [front_poll h,Device.announce t]
    rfl
  one _ := Nat.zero_le _


end Hardware

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

