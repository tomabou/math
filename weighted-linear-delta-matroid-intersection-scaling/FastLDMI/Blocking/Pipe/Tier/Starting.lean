import FastLDMI.Blocking.Pipe.Tier.Encoded

/-! The latch table computed from the supplied slots satisfies all dynamic width requirements. No charged set is needed by the algorithm. -/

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

theorem segmented (o : Board T (Axes T I) N) (S : Finset T)
    (a : Compressed.Shape s H) (b : Alt (rearrange s B)) :
    Segmented anchor (o.pad (rearrange s B)) (o.terms S) (o.pairs univ)
      (latch ll o s H) (peak o s H) H.card := by
  refine ⟨appropriate ll o a,?_,?_,?_,peak_mono _ _ _,fun _ => card_le_card inter_subset_right,?_⟩
  · intro i h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    exact pay_single ..
  · intro i h
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    simp [latch,classify]
  · refine ⟨univ.image (front o),subset_union_left,?_,fun _ => front_slots o⟩
    intro i _ t
    obtain ⟨x,rfl,y⟩ := reverse_lock _ _ _ _ _ t
    exact mem_image_of_mem _ (mem_univ _)
  intro X Y e p q
  obtain ⟨m,v⟩ := decoded b p
  obtain ⟨l,w⟩ := decoded b q
  have d : Y \ X = o.terms (o.restoreT Y \ o.restoreT X) ∪ o.pairs (o.restoreI Y \ o.restoreI X) :=
    (congrArg₂ (· \ ·) l m).trans (segment ..)
  rw [d]
  exact width ll o a v w (restore_mono o e) _

theorem endpoint (o : Board T (Axes T I) N) (a : Compressed.Shape s H)
    (b : Alt (rearrange s B)) (r : Reg (rearrange s B) (axes S D)) :
    let c := (due s H D).card
    let X := o.terms S ∪ o.pairs D
    ((latch ll o s H).fees X).card ≤ S.card + 6*c ∧ peak o s H X ≤ c := by
  dsimp only
  rw [tickets,card_union_of_disjoint (o.separate ..),o.term_card,o.pair_card,peak,(o.decoded ..).2]
  have g := toll_bound a (proper b r)
  exact ⟨by omega,hubs_due ..⟩

end Tips

end
end FastLDMI.Blocking.Tree.Tier
