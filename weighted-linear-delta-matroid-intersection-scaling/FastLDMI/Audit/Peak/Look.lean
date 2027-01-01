import FastLDMI.Audit.Peak.Turn

/-!
# Connection of the fresh row with the input to the next lane

For a represented lane the view of that sparse write is exactly the
function used in Sensor.look. The sum below leaves the original charges
for every action other than row clearing, rank testing, and blending.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

open Flow
variable (w : Zone I X K) (l : Mini I K) (old fresh : I → K)

theorem visible (lane : Lane I K) :
    let b := Mini.store w.H (slice w.H) lane
    let f := turn w b old fresh (entries w.plan.row w.H)
    let v := rankProbe w.plan.row w.H (localClear w.H b).value (w.diag b.j)
    f.value.map (fun p => (p.1,slice w.H p.2)) = v.value.map
      (fun k => (k,(localBlend w.H (w.diag b.j) (localClear w.H b).value k).value)) := by
  let b := Mini.store w.H (slice w.H) lane
  obtain ⟨a,g,_⟩ := turn_ok w b old fresh
  dsimp only
  rw [←a]
  cases e : (turn w b old fresh (entries w.plan.row w.H)).value with
  | none => rfl
  | some p =>
    rcases p with ⟨k,z⟩
    have h := (g k z e).2
    have d : slice w.H z =
        (localBlend w.H (w.diag b.j) (localClear w.H b).value k).value := by
      funext i
      by_cases m : i ∈ w.H
      · exact (hit m z).trans (h i m)
      simp only [b,localClear_ok,miss m,localBlend,later,Pi.sub_apply,Pi.smul_apply]
      simp [Zone.diag,block,m]
    exact congrArg (fun r => some (k,r)) d

variable {q : Room d}

def other (c : I → I) :=
  let v := rankProbe w.plan.row w.H (localClear w.H l).value (w.diag l.j)
  localOps 9 3 5 + Sensor.sendTime +
    match v.value with
    | none => callWith 2 + (l.seats w.H).cost
    | some k => callWith 6 +
        (Mini.first w.H w.diag c l k
          (localBlend w.H (w.diag l.j) (localClear w.H l).value k).value).cost + localOps 4 0 4

theorem look_bound (c : I → I) (z : Registry q) (h : Coils I K) :
    (turn w l old fresh (entries w.plan.row w.H)).events.length + other w l c ≤
      (Sensor.look w c z l h).cost := by
  have u := (turn_ok w l old fresh).2.2
  simp only [other,Sensor.look]
  cases e : (rankProbe w.plan.row w.H (localClear w.H l).value (w.diag l.j)).value <;>
    rw [e] at u <;> dsimp only at u ⊢ <;> omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
