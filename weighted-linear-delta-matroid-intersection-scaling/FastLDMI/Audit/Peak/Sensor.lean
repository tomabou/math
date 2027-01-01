import FastLDMI.Audit.Peak.Clear
import FastLDMI.Audit.Peak.Rank
import FastLDMI.Audit.Peak.Blend
import FastLDMI.Blocking.Pipe.Tier.LiteSensorTurn

/-!
# The two actual inputs of Sensor.look

The masked row keeps arbitrary prior storage outside the slab. The
other operand is a diagonal reference. The output of the scan selects
the later write, not a witness from the correctness theorem.
-/
namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
open LDMI Micro Arms.Dag Spool Control FastLDMI.Steps
noncomputable section

variable {I X K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {H : Finset I} {i k : I} {x y : I → K}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X}
variable [Fintype I]

theorem probe_same (o : Arms.Dag.Order I) (a : Agrees H x y) (z : I → K) :
    rankProbe o H x z = rankProbe o H y z := by
  have h := a.last (o:=o) (Agrees.refl H z)
  have v : (rankProbe o H x z).value = (rankProbe o H y z).value := by
    rw [rankProbe_ok,rankProbe_ok]
    exact a.probe (Agrees.refl H z)
  have t : (rankProbe o H x z).cost = (rankProbe o H y z).cost := by
    simp only [rankProbe,lastPair_ok,h]
    cases o.last H (Route.offer y) (Route.offer z) <;> rfl
  exact congrArg₂ MM.Result.mk v t

variable [Fintype X] (w : Zone I X K) (l : Mini I K) (old fresh : I → K)
    (ls : List I)

def examine : Evaluation (Option I × (I → K)) :=
  let t := clear l old ls
  let u := rank (.direct t.value) (.diagonal w.H w.matrix l.j) w.plan.row ls
  ⟨(u.value,t.value),[.load,.load,.jump] ++ t.events ++
    [.load,.load,.load,.load,.jump] ++ u.events ++ [.store,.store]⟩

omit [Fintype X] in
theorem examine_ok :
    let s := examine w l old (entries w.plan.row w.H)
    let r := localClear w.H l
    let v := rankProbe w.plan.row w.H r.value (w.diag l.j)
    s.value.1 = v.value ∧ Agrees w.H s.value.2 r.value ∧
    s.events.length + 3 ≤ callWith 2+r.cost+callWith 4+v.cost := by
  have t := clear_ok l old w.plan.row w.H
  have a : Agrees w.H (clear l old (entries w.plan.row w.H)).value
      (localClear w.H l).value := t.read
  have b := rank_ok (.direct (clear l old (entries w.plan.row w.H)).value)
    (.diagonal w.H w.matrix l.j) w.plan.row w.H
  have c := t.2
  have e := probe_same w.plan.row a (w.diag l.j)
  change Within _ (rankProbe _ _ (clear l old (entries w.plan.row w.H)).value
    (w.diag l.j)) at b
  rw [e] at b
  refine ⟨b.1,a,?_⟩
  have d := b.2
  simp only [examine,List.length_append,List.length_cons,List.length_nil]
  change _ ≤ 5 + _ + 9 + _
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.PeakAudit
