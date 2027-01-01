import FastLDMI.Audit.GlobalCharges.Counts

/-! # Accounting for the actual root choice with the same stored data

The branch on an empty input list is included, even though it is not
taken on a legal positive branch. The statement requires no nonempty,
size, stock, or geometric precondition. -/

namespace FastLDMI.Audit.GlobalCharges
open LDMI Pulse Global
noncomputable section
set_option maxHeartbeats 220000
set_option synthInstance.maxSize 2400

variable {V W A B K : Type}


open Slate Arbor

variable [DecidableEq V] [Fintype V] (v : Axis V) (C : Finset V)
  (m : V → V) (h : V)

theorem winner :
    (largest (children v C m).val (number v (collect v C).val m).val m h).val =
      hub v C m h := by
  obtain ⟨n,t⟩ := (collected v C).1
  rw [children_val,number_val v n,t]
  rfl

variable [DecidableEq W] (w : Axis W) (d : Depot.Grid V W)
    (x : Bed V K) (φ : V → K) (L : ℤ)

omit [Fintype V] in
theorem final_choice (l : List V) (f : V → ℕ) (j : V) (a : List V) :
    let r := (Slate.finalize v w d C h x φ L l f j a).val
    r.child = j ∧ r.sizes = f := by
  cases a <;> simp only [Slate.finalize,fromList,bind_val,ref_val,and_self]

theorem start_choice :
    let r := (Slate.start v w d C h x φ L).val
    r.child = hub v C x.m h ∧ r.sizes = Slate.size C x.m := by
  obtain ⟨n,t⟩ := (collected v C).1
  simp only [Slate.start,bind_val,ref_val]
  obtain ⟨a,b⟩ := final_choice v C h w d x φ L (children v C x.m).val
    (number v (collect v C).val x.m).val
    (largest (children v C x.m).val (number v (collect v C).val x.m).val x.m h).val
    (collect v C).val
  exact ⟨a.trans (winner v C x.m h),b.trans (by rw [number_val v n,t])⟩

omit [Fintype V] in
/-- Both outputs and the exact time. The two list lengths count
executed visits. The continuation receives precisely those lists,
the computed count array and the winning child identifier. -/
theorem start_bill :
    let a := (collect v C).val
    let b := (number v a x.m).val
    let l := (children v C x.m).val
    let j := (largest l b x.m h).val
    let next := Slate.finalize v w d C h x φ L l b j a
    let run := Slate.start v w d C h x φ L
    run.val = next.val ∧ run.val.child = j ∧ run.val.sizes = b ∧
      run.time = 32 + 70*v.len + 25*a.length + 26*l.length + next.time := by
  dsimp only
  refine ⟨rfl,?_,?_,?_⟩
  · exact (final_choice v C h w d x φ L _ _ _ _).1
  · exact (final_choice v C h w d x φ L _ _ _ _).2
  simp only [Slate.start,bind_time,ref_val,ref_time,largest_bill,
    children_bill,number_bill,collect_bill]
  omega

end
end FastLDMI.Audit.GlobalCharges
