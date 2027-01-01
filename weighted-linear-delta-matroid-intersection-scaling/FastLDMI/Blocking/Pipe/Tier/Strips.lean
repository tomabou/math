import FastLDMI.Blocking.Pipe.Tier.Latch

/-! Distinct lock edges are disjoint. Clipping deletes two coordinates per lock whose arm is selected. -/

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

omit [Fintype V]
variable (e : s.Well)
include e

theorem split (l : ∀ i ∈ H, s.lock i) : Disjoint H (H.image s.arm) := by
  refine disjoint_left.mpr ?_
  rintro i m z
  obtain ⟨j,h,rfl⟩ := mem_image.mp z
  exact Bool.false_ne_true ((e.separate j (l j h)).symm.trans (l _ m))

theorem linked (l : ∀ i ∈ H, s.lock i) : Set.InjOn s.arm ↑H :=
  fun i h j k v => e.injective i j (l i h) (l j k) v

theorem pair_card (l : ∀ i ∈ H, s.lock i) :
    (s.paired H).card = 2*H.card := by
  rw [paired,card_union_of_disjoint (split e l),card_image_of_injOn (linked e l),two_mul]

theorem trim_card (Q : Finset V) :
    (s.trim Q).card + 2*(s.links Q).card = Q.card := by
  rw [←pair_card e (show ∀ i ∈ s.links Q, s.lock i from fun _ m => (s.mem_links.mp m).2.1)]
  exact card_sdiff_add_card_eq_card s.pairs_sub

theorem disjoint_pair (l : ∀ j ∈ H, s.lock j) (t : s.lock i) (r : i ∉ H) :
    Disjoint ({i,s.arm i} : Finset V) (s.paired H) := by
  refine disjoint_left.mpr ?_
  intro j h p
  rcases mem_insert.mp h with rfl|c
  · rcases s.mem_paired.mp p with w|⟨b,d,z⟩
    · exact r w
    rw [←z,e.separate b (l b d)] at t
    contradiction
  obtain rfl := mem_singleton.mp c
  rcases s.mem_paired.mp p with w|⟨b,d,z⟩
  · exact Bool.false_ne_true ((e.separate i t).symm.trans (l _ w))
  exact r (e.injective _ _ (l b d) t z ▸ d)


end Latch

end
end FastLDMI.Blocking.Tree.Tier
