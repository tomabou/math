import FastLDMI.Execution.Directory.Update

/-! # The posted amount is determined by actual events and the two endpoint credits -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

variable [Fintype X] {c : Current X} {u : Registry q}

theorem step_balance (h : Tracks c u) (s : Workspace X) (k : Command X) :
    let a := step q c s k
    let v := account u k
    Tracks a.value.1 v.value.1 ∧ a.value.2 = v.value.2 ∧
      v.cost = a.events.length + v.value.1.credit - u.credit := by
  have same : c.edits = u.table.age := h.1.trans (congrArg Directory.age h.2)
  cases k with
  | add x p =>
    obtain ⟨g,r,t⟩ := after_ok q u.table.age (admit u.table x p) s
      (u:=u.table.admit x p) (admit_exact ..) (Directory.age_admit ..)
    simp only [step,same,h.2]
    exact ⟨⟨g,r⟩,rfl,by rw [t];rfl⟩
  | fuse x y =>
    obtain ⟨g,r,t⟩ := after_ok q u.table.age (merge u.table x y) s
      (u:=u.table.merge x y) (merge_exact ..) (Directory.age_merge ..)
    simp only [step,same,h.2]
    exact ⟨⟨g,r⟩,rfl,by rw [t];rfl⟩
  | find a =>
    obtain ⟨r,t⟩ := query_exact u.table a
    simp only [step,h.2]
    exact ⟨h,r,by rw [t];exact (Nat.add_sub_cancel (u.table.query a).cost u.credit).symm⟩

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

