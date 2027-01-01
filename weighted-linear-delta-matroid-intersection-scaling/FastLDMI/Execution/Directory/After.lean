import FastLDMI.Execution.Directory.Renew

/-! # The age test renews exactly when the stored counter reaches the interval -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section

namespace Direct

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}

theorem renew_ok (q : Room d) (c : Current X) (s : Workspace X) (h : Good c) :
    let u := renew q c s
    Good u.value ∧ u.value.data = (Directory.renew q c.data).value ∧
      u.events.length = (Directory.renew q c.data).cost := by
  unfold Good at h
  simp only [renew,h,Directory.renew]
  split
  · exact ⟨h,rfl,rfl⟩
  exact ⟨(reset_fresh d c.data s).symm,(reset_exact d c.data s).1,by
    simp only [List.length_append,(reset_exact d c.data s).2]
    rfl⟩

/-- The increment and store occur before the test, as in the
corresponding accounting rule for an update. -/
def after (q : Room d) (n : ℕ) (e : Evaluation (Directory X)) (s : Workspace X) :
    Evaluation (Current X) :=
  let c : Current X := ⟨e.value,n+1⟩
  let u := renew q c s
  ⟨u.value,pass3 ++ e.events ++ [.arithmetic,.store,.load,.load,.store,.store,.jump] ++
    u.events ++ send⟩

theorem after_ok (q : Room d) (n : ℕ) (e : Evaluation (Directory X)) (s : Workspace X)
    {u : Result (Directory X)} (a : e.Emits u.value u.cost) (h : u.value.age = n+1) :
    let w := after q n e s
    Good w.value ∧ w.value.data = (Directory.after q u).value ∧
      w.events.length = (Directory.after q u).cost := by
  obtain ⟨x,c,k⟩ := renew_ok q ⟨u.value,n+1⟩ s h.symm
  simp only [after,a.1,Directory.after,List.length_append,a.2,x,c,k]
  rw [and_iff_right trivial,and_iff_right trivial]
  change 7+u.cost+7+_+3 = 7+u.cost+1+1+5+_+3
  omega

end Direct
end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

