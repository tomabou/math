import FastLDMI.Blocking.Pipe.Tier.Segmented

/-! Shapes provide the compressed-width bound through the ordinary board decoder. -/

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

def peak (o : Board T (Axes T I) N) (s : Slots (Axes T I)) (H : Finset (Axes T I))
    (Q : Finset (Fin N)) := (hubs s H (o.restoreI Q)).card

theorem peak_mono (o : Board T (Axes T I) N) (s : Slots (Axes T I)) (H : Finset (Axes T I)) :
    Monotone (peak o s H) :=
  fun _ _ m => card_le_card (inter_subset_inter (image_mono _ (restore_mono o m)) Subset.rfl)

theorem decoded (a : Alt (rearrange s B))
    (b : Block anchor (o.pad (rearrange s B)) (o.terms S) (o.pairs univ) Q) :
    Q = o.terms (o.restoreT Q) ∪ o.pairs (o.restoreI Q) ∧ s.track.Prefix (o.restoreI Q) := by
  obtain ⟨r,F,p,J,u,h,rfl⟩ := b
  have m : F ∪ J = o.terms (o.restoreT F) ∪ o.pairs (o.restoreI J) := by
    rw [(o.pull_term p).1,o.pull_pair u h]
  rw [m] at r ⊢
  rw [(o.decoded ..).1,(o.decoded ..).2]
  exact ⟨rfl,proper a (o.reg.mp r)⟩

theorem front_slots (o : Board T (Axes T I) N) (m : Q ⊆ o.pairs univ) (v : Whole anchor Q) :
    Q.card = 2*((univ.image (front o)) ∩ Q).card := by
  let U := o.restoreI Q
  have t : (univ.image (front o)) ∩ Q = U.image (front o) := by
    ext i
    simp only [U,Board.restoreI,mem_image,mem_inter,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨j,rfl⟩,w⟩
      exact ⟨j,w,rfl⟩
    rintro ⟨j,w,rfl⟩
    exact ⟨⟨j,rfl⟩,w⟩
  have x : Q.card = (o.pairs U).card := congrArg Finset.card (o.pull_pair m v).symm
  rw [x,o.pair_card,t,card_image_of_injective _ (inject_front o),two_mul]

end Tips

end
end FastLDMI.Blocking.Tree.Tier
