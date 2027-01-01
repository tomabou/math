import FastLDMI.Blocking.Pipe.Tier.Width

/-! A physical interval decodes to the ordinary difference of its endpoint masks. -/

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

theorem portion (o : Board T (Axes T I) N) (D E : Finset (Axes T I)) :
    o.pairs (D \ E) = o.pairs D \ o.pairs E := by
  change (D \ E).image (front o) ∪ (D \ E).image (rear o) =
    (D.image (front o) ∪ D.image (rear o)) \ (E.image (front o) ∪ E.image (rear o))
  rw [image_sdiff _ _ (inject_front o),image_sdiff _ _ (inject_rear o)]
  ext u
  have v (P Q : Finset (Axes T I))
      (r : u ∈ P.image (front o)) (t : u ∈ Q.image (rear o)) : False := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp r
    obtain ⟨y,_,e⟩ := mem_image.mp t
    cases o.injective e
  simp only [mem_union,mem_sdiff]
  have a := v D E
  have b := v E D
  clear v
  tauto

theorem segment (o : Board T (Axes T I) N) (S R : Finset T) (D E : Finset (Axes T I)) :
    (o.terms S ∪ o.pairs D) \ (o.terms R ∪ o.pairs E) =
      o.terms (S \ R) ∪ o.pairs (D \ E) := by
  have x : o.terms (S \ R) = o.terms S \ o.terms R :=
    image_sdiff _ _ (o.injective.comp Sum.inl_injective)
  rw [x,portion]
  ext i
  have a : i ∈ o.terms S → i ∈ o.pairs E → False := fun m e => disjoint_left.mp (o.separate _ _) m e
  have b : i ∈ o.terms R → i ∈ o.pairs D → False := fun m e => disjoint_left.mp (o.separate _ _) m e
  simp only [mem_union,mem_sdiff]
  tauto

theorem restore_mono (o : Board T (Axes T I) N) (h : J ⊆ Q) :
    o.restoreI J ⊆ o.restoreI Q :=
  fun i r => mem_filter.mpr ⟨mem_univ i,h (mem_filter.mp r).2⟩

end Tips

end
end FastLDMI.Blocking.Tree.Tier
