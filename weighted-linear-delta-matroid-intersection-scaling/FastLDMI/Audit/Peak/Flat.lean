import FastLDMI.Audit.Peak.Peek

/-!
# Pivot scan inside the flat handler

The first stage charges two descriptor selections against the local
record allowance. This leaves the scale update, support test, combination
or installation, and remaining control separately charged.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

open Flow
variable [Fintype X] {w : Zone I X K} {rq : Room w.plan.slot}
    (l : Stage w rq) (m : Station.Inbox I K) (u : Locker rq I K)
    (warm : X → Input I K) (cold : X → Option I) (a b : X)

def remainder :=
  let x := Station.peekRow l.area m u cold a
  let y := Station.peekRow l.area m u cold b
  let z := quotient w.plan.row w.H x y
  let d := l.delta x y
  let v := l.support d.value.2
  Parcel.flatOps - 18 + 2*callWith 4 + (l.applyScale x y z.value).cost + produce 2 +
    v.cost + if v.value = false then (u.combine a b).cost else
      (Parcel.install u (u.spare.headD a) b d.value.2 d.value.1).cost

theorem flat_ok (p : Duty I X K) (h : ∀ i, (warm i).row = u.val i) :
    let t := flatHead l.area m warm cold a b w.plan.row (entries w.plan.row w.H)
    let x := Station.peekRow l.area m u cold a
    let y := Station.peekRow l.area m u cold b
    t.value = (l.delta x y).value.1 ∧
      t.events.length + remainder l m u cold a b ≤ (Station.residentFlat l m u p cold a b).cost := by
  obtain ⟨r,c⟩ := flatHead_ok l.area m warm cold a b u h w.plan.row w.H
  refine ⟨r,?_⟩
  have a₀ : 18 ≤ Parcel.flatOps := by decide
  simp only [Station.residentFlat,remainder]
  split_ifs <;> simp only [Stage.delta] <;> omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
