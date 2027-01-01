import FastLDMI.Blocking.Pipe.Scalar.MaskTile
import FastLDMI.Blocking.Pipe.Scalar.Processor

/-! Collect physical addresses, perform one rectangular task, and restore interval masks. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : Processor} {d : Curve.Sizes}

theorem countR (rs : List (Port V)) : rs.length = (projectRows rs).value.length := by simp
theorem countC (cs : List (Query W)) : cs.length = (projectColumns cs).value.length := by simp

theorem keyR (rs : List (Port V)) (i : Fin rs.length) :
    (projectRows rs).value.get (Fin.cast (countR rs) i) = (rs.get i).site := by
  change (projectRows rs).value[i.val]'(by rw [←countR];exact i.isLt) = _
  simp [List.get_eq_getElem]

theorem keyC (cs : List (Query W)) (j : Fin cs.length) :
    (projectColumns cs).value.get (Fin.cast (countC cs) j) = (cs.get j).site := by
  change (projectColumns cs).value[j.val]'(by rw [←countC];exact j.isLt) = _
  simp [List.get_eq_getElem]

def sample (s : Processor) (b : ℕ) (u : Buffer V W K) (rs : List (Port V))
    (cs : List (Query W)) :=
  let a := projectRows rs
  let c := projectColumns cs
  let t := s.use b u a.value c.value
  let q := maskTile rs cs (fun i j => t.value (Fin.cast (countR rs) i) (Fin.cast (countC cs) j))
  Result.mk q.value (callWith 1+a.cost+callWith 1+c.cost+callWith 5+t.cost+callWith 3+q.cost+produce 1)

theorem sample_rule (v : Coupon s b i j k n) (a : 0 < i) (c : 0 < j)
    (u : Buffer V W K) (rs : List (Port V)) (r : rs.length ≤ i) (q : u.pending.length ≤ k) :
    BlockRule j (900*n) (sample s b u rs) (response u rs) := by
  have w := v.work
  have x := (Nat.le_mul_of_pos_left j a).trans v.area
  have y := (Nat.le_mul_of_pos_right i c).trans v.area
  have t (cs : List (Query W)) (h : cs.length ≤ j) := v.run u
    (projectRows rs).value (projectColumns cs).value
    ((countR _).symm.le.trans r) ((countC _).symm.le.trans h) q
  refine ⟨c,by omega,?_,?_⟩
  · intro cs h
    simp only [sample,(t cs h).1,keyR,keyC]
    exact maskTile_value ..
  intro cs h
  have p := (t cs h).2
  have g := projectRows_cost rs
  have l := projectColumns_cost cs
  have d := maskTile_cost rs cs (fun v z => (s.use b u
    (projectRows rs).value (projectColumns cs).value).value
      (Fin.cast (countR rs) v) (Fin.cast (countC cs) z))
  have e := (Nat.mul_le_mul r h).trans v.area
  simp only [sample]
  scalar_charges

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
