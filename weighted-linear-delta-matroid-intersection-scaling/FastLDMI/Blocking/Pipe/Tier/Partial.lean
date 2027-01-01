import FastLDMI.Blocking.Pipe.Tier.Regional

/-! Composition and transport of partial pivots along an interval of successes. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]
  {A B C D E : Matrix V V K} {W X Y Q S T H : Finset V} {i j u v : V}

theorem agree_chain (a : Arms.Agree A B W) (b : Arms.Agree B C W) : Arms.Agree A C W :=
  fun i h j k => (a i h j k).trans (b i h j k)

namespace Partial

theorem identity (a : Alt A) (W : Finset V) : Partial A W ∅ A :=
  ⟨a,a,empty_subset _,A,a,Pivot.nil _,fun _ _ _ _ => rfl⟩

variable (p : Partial A W Q B)
include p

theorem regular : Reg A Q := by
  obtain ⟨C,a,q,_⟩ := p.valid
  simpa [xor_union (show Disjoint Q ∅ by simp)] using (q.reg p.before a ∅).mp (reg_empty _)

theorem leftover (q : Partial A W Q C) : Arms.Agree B C (W \ Q) := by
  obtain ⟨B',a,h,e⟩ := p.valid
  obtain ⟨C',b,l,d⟩ := q.valid
  have s := same_pivot p.before a h l (show Arms.Agree A A W from fun _ _ _ _ => rfl) p.sub
  exact agree_chain e.symm (agree_chain s d)

theorem disjoint (m : T ⊆ W \ Q) : Disjoint Q T :=
  disjoint_left.mpr (fun _ v k => (mem_sdiff.mp (m k)).2 v)

theorem join (q : Partial B (W \ Q) T C) : Partial A W (Q ∪ T) C := by
  obtain ⟨B',a,h,e⟩ := p.valid
  obtain ⟨C',b,l,d⟩ := q.valid
  have r := q.regular.congr (e.sub q.sub)
  obtain ⟨D,y,k⟩ := r.pivot a
  have v := h.comp k
  rw [xor_union (p.disjoint q.sub)] at v
  exact ⟨p.before,q.after,union_subset p.sub (q.sub.trans sdiff_subset),
    Matrix.of D,y,v,by
      rw [show W \ (Q ∪ T) = (W \ Q) \ T by ext; simp; tauto]
      exact agree_chain (same_pivot (D:=C') (B:=Matrix.of D) a y k l e q.sub) d⟩

theorem reg (m : T ⊆ W \ Q) : Reg B T ↔ Reg A (Q ∪ T) := by
  obtain ⟨C,a,q,e⟩ := p.valid
  rw [←reg_congr (e.sub m),q.reg p.before a,xor_union (p.disjoint m)]

end Partial

end
end FastLDMI.Blocking.Tree.Tier
