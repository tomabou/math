import FastLDMI.Execution.Directory.Covered

/-! # No earlier credit or initialization assumption is required -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

variable [Fintype X]

/-- All operations of the fresh directory are covered, for every
observed command stream and arbitrary old data in all scratch blocks.
The count on the left is a length of actual operations with no potential
or subtraction in its definition. -/
theorem fresh (q : Room d) (σ : X → X) (Z : Finset X)
    (s : Scratch X) (l : Requests X) :
    let c := initial d σ Z s
    let u := Registry.create q σ Z
    let a := history q c.value l
    let v := bills u.value l
    Tracks a.value.1 v.1 ∧ a.value.2 = v.2.1 ∧
    (c.events ++ a.events).length + v.1.credit ≤ u.cost + v.2.2.sum ∧
    u.cost + v.2.2.sum ≤ 200*(d.axis.len+1) + l.length*(512*q.term) := by
  let u := Registry.create q σ Z
  obtain ⟨i,j,e⟩ := initial_ok d σ Z s
  have a : Tracks (initial d σ Z s).value u.value := ⟨i,j⟩
  obtain ⟨h,k,r⟩ := cancels a l
  obtain ⟨_,_,b,g⟩ := Registry.create_ok q σ Z
  change u.value.credit = 0 at b
  change _ = u.cost at e
  rw [b,Nat.add_zero] at r
  refine ⟨h,k,?_,Nat.add_le_add g (total_cap u.value l)⟩
  dsimp only
  rw [List.length_append,e,Nat.add_assoc]
  exact Nat.add_le_add_left r _

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

