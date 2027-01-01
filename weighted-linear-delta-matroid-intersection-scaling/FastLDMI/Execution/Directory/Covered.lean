import FastLDMI.Execution.Directory.Sequence

/-! # The charge for any stream covers all physical operations and its final balance -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

variable [Fintype X] {c : Current X} {u : Registry q}

theorem cancels (h : Tracks c u) (l : Requests X) :
    let a := history q c l
    let v := bills u l
    Tracks a.value.1 v.1 ∧ a.value.2 = v.2.1 ∧
      a.events.length + v.1.credit ≤ v.2.2.sum + u.credit := by
  induction l generalizing u c with
  | nil => exact ⟨h,rfl,le_rfl⟩
  | cons i l ih =>
    obtain ⟨k,s⟩ := i
    have g := step_balance h s k
    have w := (minimal h s k _).mp le_rfl
    obtain ⟨good,ans,e⟩ := ih g.1
    simp only [history,bills,List.length_append,List.sum_cons]
    refine ⟨good,congrArg₂ List.cons g.2.1 ans,?_⟩
    omega

theorem total_cap (u : Registry q) (l : Requests X) :
    (bills u l).2.2.sum ≤ l.length * (512*q.term) := by
  induction l generalizing u with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    obtain ⟨k,s⟩ := i
    simp only [bills,List.sum_cons,List.length_cons]
    rw [Nat.succ_mul l.length,Nat.add_comm]
    exact Nat.add_le_add (ih _) (account_bound u k)

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

