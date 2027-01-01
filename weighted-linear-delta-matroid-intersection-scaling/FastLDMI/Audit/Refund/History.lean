import FastLDMI.Audit.Refund.Split

/-! # An equality on every history, including both endpoint balances -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

/-- Only the command types and the counter are consulted. -/
def losses (q : Room d) : ℕ → Requests X → List ℕ
  | _, [] => []
  | a, (k,_)::l => loss q a k :: losses q (advance q a k) l

variable [Fintype X]

/-- Local settlements in the exact states passed to the next request. -/
def amounts (u : Registry q) : Requests X → List ℕ
  | [] => []
  | (k,_)::l =>
    let v := account u k
    Credit.settled u.credit v.value.1.credit v.cost :: amounts v.value.1 l

theorem history_eq (h : Tracks c u) (l : Requests X) :
    let e := history q c l
    let v := bills u l
    Tracks e.value.1 v.1 ∧ e.value.2 = v.2.1 ∧
    e.events.length + (losses q c.edits l).sum = (amounts u l).sum ∧
    (amounts u l).sum + v.1.credit = v.2.2.sum + u.credit := by
  induction l generalizing c u with
  | nil => exact ⟨h,rfl,rfl,rfl⟩
  | cons i l ih =>
    obtain ⟨k,s⟩ := i
    obtain ⟨a,x,_⟩ := step_balance h s k
    obtain ⟨g,t,j,z⟩ := ih a
    have f := settles_step h s k
    have m := split_step h s k
    simp only [history,amounts,bills,losses,List.sum_cons,List.length_append]
    rw [counter] at j
    exact ⟨g,congrArg₂ List.cons x t,by omega,by omega⟩

theorem fresh_eq (q : Room d) (σ : X → X) (Z : Finset X) (s : Scratch X)
    (l : Requests X) :
    let i := initial d σ Z s
    let b := Registry.create q σ Z
    let e := history q i.value l
    let v := bills b.value l
    Tracks e.value.1 v.1 ∧ e.value.2 = v.2.1 ∧
    (i.events ++ e.events).length + (losses q 0 l).sum + v.1.credit =
      b.cost + v.2.2.sum ∧
    b.cost + v.2.2.sum ≤ 200*(d.axis.len+1) + l.length*(512*q.term) := by
  obtain ⟨g,t,cost⟩ := initial_ok d σ Z s
  have h : Tracks (initial d σ Z s).value (Registry.create q σ Z).value := ⟨g,t⟩
  obtain ⟨a,x,m,j⟩ := history_eq h l
  obtain ⟨_,_,z,b⟩ := Registry.create_ok q σ Z
  rw [z] at j
  change (initial d σ Z s).events.length = (Registry.create q σ Z).cost at cost
  rw [show (initial d σ Z s).value.edits = 0 from rfl] at m
  dsimp only
  refine ⟨a,x,?_,Nat.add_le_add b (total_cap _ l)⟩
  rw [List.length_append]
  omega

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
