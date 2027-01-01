import FastLDMI.Blocking.Pipe.Tier.Runtime

/-! An epoch source on the padded axes stores the distinct heavy stars in the proof invariant only. -/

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
  [DecidableEq T] [DecidableEq I] {N n i j k m w L t b a q C G p r : ℕ}
  {s : Slots (Axes T I)} {H D E U Z : Finset (Axes T I)}
  {B : Matrix (Axes T I) (Axes T I) K} {x y z : Axes T I}
  {S R : Finset T} {o : Board T (Axes T I) N} {u v : Fin N}
  {Q W F J P : Finset (Fin N)}


open Board Tips
namespace Epoch
namespace Mounted
variable {ll : Axis (Axes T I)} {tt : Axis T}
  {d : Curve.Sizes} {π : Plan} {θ : MM.Kernels} {X : Curve.Schedule}
  {A : Mat (Axes T (Axes T I)) K} {E₀ : MM.Seed} {Z₀ : Format.Kit}
  {ε : ℝ}

def source (d : Curve.Sizes) (o : Board T (Axes T I) d.capacity)
    (s : Slots (Axes T I)) (H : Finset (Axes T I)) (A : Mat (Axes T (Axes T I)) K)
    (S : Finset T) : Source d K :=
  ⟨o.pad A,o.terms S,o.pairs univ,peak o s H,H.card⟩

theorem sound (ll : Axis (Axes T I)) (d : Curve.Sizes) (o : Board T (Axes T I) d.capacity)
    (S : Finset T) (a : Compressed.Shape s H) (b : Alt (rearrange s B)) :
    Sound (source d o s H (rearrange s B) S) anchor (latch ll o s H) o.num := by
  refine ⟨segmented ll o S a b,o.inside S univ,?_⟩
  intro u h x
  obtain ⟨i,rfl,w⟩ := reverse_lock _ _ _ _ _ h
  rw [connection] at x
  exact disjoint_left.mp (o.separate S univ) x
    (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

end Mounted
end Epoch

end
end FastLDMI.Blocking.Tree.Tier
