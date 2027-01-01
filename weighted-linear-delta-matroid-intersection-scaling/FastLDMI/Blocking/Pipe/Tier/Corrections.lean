import FastLDMI.Blocking.Pipe.Tier.Bend

/-! Cancellation on discarded arms and exact preservation of all rows outside them. -/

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

variable {f x : V → K}
open Arms.Restore

variable (d : s.Sound A W) (a : Alt A) (m : Y ⊆ W)
include d a m

theorem other (i : V) (h : i ∈ W) (j : V) (u : j ∈ s.links Y) (v : i ≠ s.arm j) :
    A i j = 0 := by
  obtain ⟨p,q,t⟩ := s.mem_links.mp u
  rw [a.skew,d.unit j (m p) q (m t) i h,if_neg v,neg_zero]

theorem idle_row (x : V → K) {i : V} (h : i ∈ W) (b : i ∉ (s.links Y).image s.arm) :
    mv A (x+s.bend A Y x) i = mv A x i := by
  have w := mv_vanish (A:=A) (x:=i) (s.bend_support A Y x)
    (fun j u => other d a m _ h j u fun e => b (mem_image.mpr ⟨j,u,e.symm⟩))
  change (A i ⬝ᵥ (x+_)) = A i ⬝ᵥ x
  rw [dotProduct_add,show A i ⬝ᵥ s.bend A Y x = 0 from w,add_zero]

theorem cancel (x : V → K) {i : V} (h : i ∈ s.links Y) :
    mv A (x+s.bend A Y x) (s.arm i) = 0 := by
  obtain ⟨p,q,t⟩ := s.mem_links.mp h
  change A (s.arm i) ⬝ᵥ (x+_) = 0
  rw [dotProduct_add]
  change mv A x _ + mv A (s.bend A Y x) _ = 0
  rw [mv_sum A (s.bend_support A Y x),sum_eq_single_of_mem i h]
  · rw [a.skew,d.unit i (m p) q (m t) _ (m t),if_pos rfl,bend,if_pos h,neg_mul,one_mul,
      add_neg_cancel]
  intro j b e
  have z : s.arm i ≠ s.arm j := fun f => e
    (d.injective j i (s.mem_links.mp b).2.1 q f.symm)
  rw [other d a m _ (m t) j b z,zero_mul]

end Latch

end
end FastLDMI.Blocking.Tree.Tier
