import FastLDMI.Blocking.Pipe.Tier.Slices

/-! The small pivot width is at most the number of fee coordinates plus two per distinct compressed hub visited so far. -/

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

theorem internal_bound (s : Slots (Axes T I)) (H D : Finset (Axes T I)) :
    D.card ≤ (toll s H D).card + (beginnings ll s H D).card + (internals ll s H D).card := by
  have h := card_filter_add_card_filter_not (s:=D) (Heavy s H)
  have v := card_filter_add_card_filter_not (s:=D.filter (Heavy s H)) (fun i => prior ll s i ∈ D)
  simp only [filter_filter] at v
  unfold internals toll beginnings
  omega

theorem linked_bound (o : Board T (Axes T I) N) (s : Slots (Axes T I))
    (H D : Finset (Axes T I)) (S : Finset T) :
    (internals ll s H D).card ≤ ((latch ll o s H).links (o.terms S ∪ o.pairs D)).card := by
  apply card_le_card_of_injOn (front o) _ (inject_front o).injOn
  intro x h
  obtain ⟨m,b,p⟩ := mem_filter.mp h
  refine (Latch.mem_links _).mpr ⟨mem_union_right _ ((o.pair_at D x).mpr m),
    (locked ..).mpr b,?_⟩
  rw [connection]
  exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ p))

theorem width (o : Board T (Axes T I) N) (a : Compressed.Shape s H) (q : s.track.Prefix E)
    (p : s.track.Prefix D) (t : E ⊆ D) (S : Finset T) :
    let f := latch ll o s H
    let J := o.terms S ∪ o.pairs (D \ E)
    (f.trim J).card ≤ (f.fees J).card + 2*(hubs s H D).card := by
  let U := D \ E
  have b := beginning_bound ll a q p t
  have l := linked_bound ll o s H U S
  have w := internal_bound ll s H U
  have u := Latch.trim_card (neat ll o a) (o.terms S ∪ o.pairs U)
  rw [card_union_of_disjoint (o.separate ..),o.pair_card] at u
  dsimp only
  rw [tickets,card_union_of_disjoint (o.separate ..),o.pair_card]
  unfold U at *
  omega

end Tips

end
end FastLDMI.Blocking.Tree.Tier
