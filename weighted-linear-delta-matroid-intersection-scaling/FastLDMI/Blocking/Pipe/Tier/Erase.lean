import FastLDMI.Blocking.Pipe.Tier.Strips

/-! Each isolated lock-arm pivot leaves the remaining square exactly unchanged. -/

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

namespace Latch
variable {s : Latch V}

namespace Sound
variable (a : s.Sound A W)
include a

omit [Fintype V] in
theorem restrict (t : T ⊆ W) : s.Sound A T :=
  ⟨a.toWell,fun i x l y j z => a.unit i (t x) l (t y) j (t z)⟩

theorem pivot (x : Alt A) (l : s.lock i) (m : i ∈ W) (v : s.arm i ∈ W) :
    Partial A W {i,s.arm i} A := by
  have h : Edge A i (s.arm i) := by
    rw [Edge,a.unit i m l v _ v,if_pos rfl]
    exact one_ne_zero
  refine ⟨x,x,insert_subset m (singleton_subset_iff.mpr v),Matrix.of (LDMI.pivot A i (s.arm i)),
    x.pivot ..,pivot_correct x h,?_⟩
  have e (k : V) (w : k ∈ W \ {i,s.arm i}) : col A i k = 0 := by
    obtain ⟨p,d⟩ := mem_sdiff.mp w
    simp only [mem_insert,mem_singleton,not_or] at d
    rw [col,x.skew,a.unit i m l v k p,if_neg d.2,LDMI.basis,if_neg d.1]
    simp
  intro j r k t
  simp [LDMI.pivot,e j r,e k t]

theorem peel (x : Alt A) (l : ∀ i ∈ H, s.lock i) (w : s.paired H ⊆ W) :
    Partial A W (s.paired H) A := by
  induction H using Finset.induction_on generalizing W with
  | empty => simpa [paired] using Partial.identity x W
  | @insert i H r ih =>
    have d : s.paired (insert i H) = {i,s.arm i} ∪ s.paired H := by
      ext j;simp [paired];tauto
    rw [d] at w ⊢
    have m := l i (mem_insert_self _ _)
    have k := fun j h => l j (mem_insert_of_mem h)
    have h := disjoint_pair a.toWell k m r
    apply (a.pivot x m (w (by simp)) (w (by simp))).join
    exact ih (a.restrict sdiff_subset) k (fun _ e =>
      mem_sdiff.mpr ⟨w (mem_union_right _ e),fun j => disjoint_left.mp h j e⟩)

end Sound

end Latch

end
end FastLDMI.Blocking.Tree.Tier
