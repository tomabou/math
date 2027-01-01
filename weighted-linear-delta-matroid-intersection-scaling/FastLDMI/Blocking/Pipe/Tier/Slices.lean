import FastLDMI.Blocking.Pipe.Tier.Toll

/-! Between nested prefixes, every heavy label except the first on each participating hub has its immediate predecessor in this same interval. -/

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

def beginnings (s : Slots (Axes T I)) (H D : Finset (Axes T I)) :=
  D.filter fun i => Heavy s H i ∧ prior ll s i ∉ D

def internals (s : Slots (Axes T I)) (H D : Finset (Axes T I)) :=
  D.filter fun i => Heavy s H i ∧ prior ll s i ∈ D

theorem reaches (q : s.track.Prefix E) (m : x ∈ E) (e : s.hub y = s.hub x)
    (k : y ∈ D) (h : s.track.Prefix D) (t : E ⊆ D) (u : s.track.level y ≤ s.track.level x) :
    y ∈ E := by
  obtain ⟨z,b,g,v⟩ := q.reach m _ u
  exact (h.unique _ (t b) _ k (g.trans e.symm) v) ▸ b

theorem earliest (a : Compressed.Shape s H) (q : s.track.Prefix E) (p : s.track.Prefix D)
    (t : E ⊆ D) (m : x ∈ beginnings ll s H (D \ E)) (w : y ∈ D \ E)
    (g : s.hub y = s.hub x) : s.track.level x ≤ s.track.level y := by
  obtain ⟨c,r,b⟩ := mem_filter.mp m
  have e := follows ll s x a r
  obtain ⟨z,v,f⟩ := p.prev x (sdiff_subset c) (Nat.zero_lt_of_lt (height a r))
  have d : prior ll s x ∈ D := prior_unique a r f e ▸ v
  have h : prior ll s x ∈ E := by_contra fun n => b (mem_sdiff.mpr ⟨d,n⟩)
  have l := e.2
  by_contra! y₀
  exact (mem_sdiff.mp w).2 (reaches q h (g.trans e.1) (sdiff_subset w) p t (by omega))

theorem beginning_bound (a : Compressed.Shape s H) (q : s.track.Prefix E)
    (p : s.track.Prefix D) (t : E ⊆ D) :
    (beginnings ll s H (D \ E)).card ≤ (hubs s H D).card := by
  apply card_le_card_of_injOn s.hub
  · intro x m
    obtain ⟨h,e,_⟩ := mem_filter.mp m
    exact mem_inter.mpr ⟨mem_image_of_mem _ (sdiff_subset h),e.1⟩
  intro x m y v l
  have u := (mem_filter.mp m).1
  have w := (mem_filter.mp v).1
  exact p.unique _ (sdiff_subset u) _ (sdiff_subset w) l
    (le_antisymm (earliest ll a q p t m w l.symm) (earliest ll a q p t v u l))

end Tips

end
end FastLDMI.Blocking.Tree.Tier
