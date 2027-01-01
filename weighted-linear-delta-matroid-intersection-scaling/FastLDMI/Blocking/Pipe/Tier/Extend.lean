import FastLDMI.Blocking.Pipe.Tier.Corrections

/-! The transformed kernel problem is singular and of even order. Any nonzero constrained solution supplies the exact residual line. -/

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

variable (d : s.Sound A W) (m : Y ⊆ W)
include d m

theorem extend (a : Alt A) (p : Arms.flat A (s.trim Y) (s.normal A Y f) x) :
    Arms.flat A Y f (x+s.bend A Y x) := by
  refine ⟨⟨?_,?_⟩,(s.bend_dot A Y f x).symm.trans p.2⟩
  · intro i k
    rw [Pi.add_apply,p.1.1 i (fun y => k (sdiff_subset y)),
      s.bend_support A Y x i (fun y => k (s.links_sub y)),zero_add]
  intro i h
  by_cases v : i ∈ (s.links Y).image s.arm
  · obtain ⟨j,b,rfl⟩ := mem_image.mp v
    exact cancel d a m x b
  rw [idle_row d a m x (m h) v]
  by_cases t : i ∈ s.links Y
  · obtain ⟨_,l,w⟩ := s.mem_links.mp t
    refine mv_vanish p.1.1 ?_
    intro j b
    have c : j ≠ s.arm i := fun r => (mem_sdiff.mp b).2
      (mem_union_right _ (mem_image.mpr ⟨i,t,r.symm⟩))
    rw [d.unit i (m h) l (m w) j (m (sdiff_subset b)),if_neg c]
  exact p.1.2 i (mem_sdiff.mpr ⟨h,fun r => v ((mem_union.mp r).resolve_left t)⟩)

theorem broken (p : Broken A Y) : Broken A (s.trim Y) := by
  have n := trim_card d.toWell Y
  have t := p.even
  exact ⟨p.alt,by omega,fun r => p.singular ((d.trim_ok p.alt m).mp r)⟩

theorem active (p : Broken A Y) : (s.trim Y).Nonempty := by
  by_contra c
  apply (broken d m p).singular
  rw [not_nonempty_iff_eq_empty.mp c]
  exact reg_empty A

end Latch

end
end FastLDMI.Blocking.Tree.Tier
