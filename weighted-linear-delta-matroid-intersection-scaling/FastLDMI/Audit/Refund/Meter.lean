import FastLDMI.Audit.Refund.Batch
import FastLDMI.Blocking.Pipe.Tier.LiteMeter

/-! # Lift the existing linear handle relation to physical command histories -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
open LDMI Control FastLDMI.Steps
open MM (Result)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000

variable {X : Type} [LinearOrder X] {d : Arms.Dag.Order X} {q : Room d}
    {c : Current X} {u : Registry q} {a : ℕ}

variable [Fintype X] {v w : Registry q} {n m : ℕ}

omit [Fintype X] in
theorem append_work (f g : Batch X) (q : Room d) (c : Current X) :
    (f.join g).work q c =
      f.work q c + g.work q (history q c f.calls).value.1 := by
  have k (l : Requests X) (c : Current X) :
      (history q c (l ++ g.calls)).events.length =
      (history q c l).events.length +
      (history q (history q c l).value.1 g.calls).events.length := by
    induction l generalizing c with
    | nil =>
      simp only [List.nil_append,history,List.length_nil,Nat.zero_add]
    | cons i l ih =>
      obtain ⟨x,s⟩ := i
      simp only [List.cons_append,history,List.length_append]
      have := ih (step q c s x).value.1
      omega
  simp only [Batch.work,Batch.join,k]
  omega

theorem meter_calls (s : Workspace X) (p : Credit.Meter q u v n m) (h : Tracks c u) :
    ∃ f : Batch X, f.Billed u v n ∧ f.work q c = m := by
  induction p generalizing c with
  | ordinary x i =>
    exact ⟨_,Batch.billed_idle x i,rfl⟩
  | fuse x i j =>
    refine ⟨_,Batch.billed_one x (.fuse i j) s,?_⟩
    have y := h.1.trans (congrArg Directory.age h.2)
    simp only [Batch.work,Batch.one,history,List.length_append,List.length_nil,
      Nat.zero_add,Nat.add_zero,step_time q h.1 s (.fuse i j) rfl,y]
    exact (fuse_time ..).symm
  | reset x i flag =>
    refine ⟨_,Batch.billed_one x (.add i flag) s,?_⟩
    have y := h.1.trans (congrArg Directory.age h.2)
    simp only [Batch.work,Batch.one,history,List.length_append,List.length_nil,
      Nat.zero_add,Nat.add_zero,step_time q h.1 s (.add i flag) rfl,y]
    exact (add_time ..).symm
  | next _ _ ih jh =>
    obtain ⟨f,a,z⟩ := ih h
    obtain ⟨g,b,t⟩ := jh (a.receipt h).1
    exact ⟨_,a.join b,by rw [append_work,z,t]⟩

theorem meter_receipt (s : Workspace X) (p : Credit.Meter q u v n m) (h : Tracks c u) :
    ∃ f : Batch X, f.Billed u v n ∧
    Tracks (history q c f.calls).value.1 v ∧
    f.work q c = m ∧ m + f.waste q c = Credit.settled u.credit v.credit n := by
  obtain ⟨f,b,rfl⟩ := meter_calls s p h
  obtain ⟨a,_,_,j⟩ := b.receipt h
  exact ⟨f,b,a,rfl,j⟩

theorem linear_receipt (s : Workspace X) (p : Credit.Linear u v n) (h : Tracks c u) :
    ∃ f : Batch X, f.Billed u v n ∧
    Tracks (history q c f.calls).value.1 v ∧
    f.work q c + f.waste q c = Credit.settled u.credit v.credit n := by
  obtain ⟨t,a⟩ := p
  obtain ⟨f,b,g,_,_⟩ := meter_receipt s a h
  exact ⟨f,b,g,(b.receipt h).2.2.2⟩

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite.Direct.Refund
