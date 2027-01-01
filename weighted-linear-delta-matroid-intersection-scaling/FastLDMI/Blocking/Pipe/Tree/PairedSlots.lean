import FastLDMI.Blocking.Pipe.Tree.Unpack

/-! Forward terminal and paired masks with their exact support cardinalities. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

open Sum
namespace Boarding
variable {K T I : Type} [Field K] [DecidableEq K] [DecidableEq T] [DecidableEq I]
  [Fintype T] [Fintype I] {N k C G L p q m n r t i j w a b : ℕ}
  {A : Mat (Axes T I) K} {live S P : Finset T} {U V : Finset I}
  {F H R : Finset (Fin N)} {u v : Fin N} {tt : Axis T} {ll : Axis I}
  {θ : MM.Kernels} {d : Curve.Sizes} {x : Curve.Schedule}

namespace Board
variable (o : Board T I N)

def terms (S : Finset T) := S.image (fun i => o.place (inl i))
def pairs (U : Finset I) :=
  U.image (fun i => o.place (inr (inl i))) ∪ U.image (fun i => o.place (inr (inr i)))

theorem mapped (S : Finset T) (U : Finset I) :
    (axes S U).image o.place = o.terms S ∪ o.pairs U := by
  ext i
  simp only [mem_image,terms,pairs,mem_union]
  constructor
  · rintro ⟨t,h,rfl⟩
    rcases t with t|t|t
    · exact .inl ⟨t,by simpa [axes] using h,rfl⟩
    · exact .inr (.inl ⟨t,by simpa [axes] using h,rfl⟩)
    exact .inr (.inr ⟨t,by simpa [axes] using h,rfl⟩)
  rintro (⟨t,h,rfl⟩ | ⟨t,h,rfl⟩ | ⟨t,h,rfl⟩) <;>
    exact ⟨_,by simp [axes,h],rfl⟩

theorem term_card (S : Finset T) : (o.terms S).card = S.card :=
  card_image_of_injective _ (o.injective.comp Sum.inl_injective)

theorem pair_card (U : Finset I) : (o.pairs U).card = U.card + U.card := by
  have t := card_image_of_injective (axes (∅ : Finset T) U) o.injective
  rw [o.mapped,axes_card] at t
  simpa [terms] using t

theorem separate (S : Finset T) (U : Finset I) : Disjoint (o.terms S) (o.pairs U) := by
  apply disjoint_left.mpr
  intro i h m
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  rcases mem_union.mp m with e|e <;>
    obtain ⟨k,_,w⟩ := mem_image.mp e <;> cases o.injective w

theorem inside (S : Finset T) (U : Finset I) : Below o.num (o.terms S ∪ o.pairs U) := by
  rw [← o.mapped]
  intro i h
  obtain ⟨_,_,rfl⟩ := mem_image.mp h
  exact o.within _

end Board
end Boarding

end
end FastLDMI.Blocking.Tree
