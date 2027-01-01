import FastLDMI.Blocking.Pipe.Tier.Appropriate

/-! The scalar fee counts ordinary tickets and the two low tiers of each charged hub. All prefix witnesses are actual regular supports. -/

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

def toll (s : Slots (Axes T I)) (H D : Finset (Axes T I)) :=
  D.filter fun i => ¬ Heavy s H i

def hubs (s : Slots (Axes T I)) (H D : Finset (Axes T I)) := D.image s.hub ∩ H

abbrev due (s : Slots (Axes T I)) (H D : Finset (Axes T I)) :=
  Shelf.charged s.track s.hub H D

theorem hubs_due (s : Slots (Axes T I)) (H D : Finset (Axes T I)) :
    (hubs s H D).card ≤ (due s H D).card := by
  apply le_trans _ (card_image_le (f:=s.hub))
  apply card_le_card
  intro j h
  obtain ⟨x,m,rfl⟩ := mem_image.mp (mem_inter.mp h).1
  obtain ⟨y,n,g⟩ := Track.top_exists m s.track
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨(Track.mem_top.mp n).1,.inr n⟩,g⟩

def tier (s : Slots (Axes T I)) (H D : Finset (Axes T I)) (i : ℕ) :=
  D.filter fun x => s.hub x ∈ H ∧ s.track.level x = i

theorem tier_card (w : s.track.Prefix D) (H : Finset (Axes T I)) (i : ℕ) :
    (tier s H D i).card ≤ (hubs s H D).card := by
  apply card_le_card_of_injOn s.hub
  · intro x h
    obtain ⟨m,t,_⟩ := mem_filter.mp h
    exact mem_inter.mpr ⟨mem_image_of_mem _ m,t⟩
  intro x u y v e
  obtain ⟨m,_,d⟩ := mem_filter.mp u
  obtain ⟨n,_,f⟩ := mem_filter.mp v
  exact w.unique x m y n e (d.trans f.symm)

end Tips

end
end FastLDMI.Blocking.Tree.Tier
