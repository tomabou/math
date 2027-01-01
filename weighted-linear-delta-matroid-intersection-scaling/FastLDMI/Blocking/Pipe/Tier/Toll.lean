import FastLDMI.Blocking.Pipe.Tier.Meters

/-! Three fee labels per reported label suffice even when both low heights are used. Charges add across disjoint time intervals. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


open Sum Global.Finder Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [Fintype T] [Fintype I]
  [DecidableEq T] [DecidableEq I] {N n i j k m w q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J L P : Finset (Fin N)}

namespace Tips

variable (ll : Axis (Axes T I))

theorem toll_bound (a : Compressed.Shape s H) (w : s.track.Prefix D) :
    (toll s H D).card ≤ 3*(due s H D).card := by
  have u : toll s H D ⊆ due s H D ∪ (tier s H D 0 ∪ tier s H D 1) := by
    intro x h
    obtain ⟨m,z⟩ := mem_filter.mp h
    by_cases t : s.hub x ∈ H
    · have v : ¬3 ≤ s.height x := fun l => z ⟨t,l⟩
      apply mem_union_right
      simp only [tier,mem_union,mem_filter,m,t,level a,true_and]
      omega
    exact mem_union_left _ (mem_filter.mpr ⟨m,.inl t⟩)
  have e := (card_le_card u).trans (card_union_le ..)
  have p := (card_union_le ..).trans (Nat.add_le_add (tier_card w H 0) (tier_card w H 1))
  have y := hubs_due s H D
  omega

theorem tickets (o : Board T (Axes T I) N) (s : Slots (Axes T I)) (H D : Finset (Axes T I)) (S : Finset T) :
    (latch ll o s H).fees (o.terms S ∪ o.pairs D) = o.terms S ∪ o.pairs (toll s H D) := by
  ext v
  rw [Latch.mem_fees]
  simp only [Board.terms,Board.pairs,mem_union,mem_image,toll,mem_filter]
  constructor
  · rintro ⟨h,p⟩
    rcases h with m | (⟨x,w,rfl⟩|⟨x,w,rfl⟩)
    · exact .inl m
    · exact .inr (.inl ⟨x,⟨w,(pay_front ll o s H x).mp p⟩,rfl⟩)
    exact .inr (.inr ⟨x,⟨w,(pay_rear ll o s H x).mp p⟩,rfl⟩)
  rintro (⟨i,m,rfl⟩|(⟨x,⟨m,p⟩,rfl⟩|⟨x,⟨m,p⟩,rfl⟩))
  · exact ⟨.inl ⟨i,m,rfl⟩,pay_single ..⟩
  · exact ⟨.inr (.inl ⟨x,m,rfl⟩),(pay_front ll o s H x).mpr p⟩
  exact ⟨.inr (.inr ⟨x,m,rfl⟩),(pay_rear ll o s H x).mpr p⟩

end Tips

end
end FastLDMI.Blocking.Tree.Tier
