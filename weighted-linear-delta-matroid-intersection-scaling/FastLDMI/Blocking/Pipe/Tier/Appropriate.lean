import FastLDMI.Blocking.Pipe.Tier.Billable

/-! Each stored lock has a single unit entry, including after padding to the scheduler's board. -/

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

theorem inject_front (o : Board T (Axes T I) N) : Function.Injective (front o) :=
  fun _ _ h => Sum.inl.inj (Sum.inr.inj (o.injective h))

theorem inject_rear (o : Board T (Axes T I) N) : Function.Injective (rear o) :=
  fun _ _ h => Sum.inr.inj (Sum.inr.inj (o.injective h))

theorem neat (o : Board T (Axes T I) N) (a : Compressed.Shape s H) :
    (latch ll o s H).Well := by
  constructor
  · intro i h
    obtain ⟨x,rfl,t⟩ := reverse_lock _ _ _ _ _ h
    rw [connection,unlatch]
  intro i j r t v
  obtain ⟨x,rfl,h⟩ := reverse_lock _ _ _ _ _ r
  obtain ⟨y,rfl,e⟩ := reverse_lock _ _ _ _ _ t
  rw [connection,connection] at v
  have d := inject_rear o v
  have c := follows ll s y a e
  rw [←d] at c
  exact congrArg _ (after_unique a h e (follows ll s x a h) c)

theorem appropriate (o : Board T (Axes T I) N) (a : Compressed.Shape s H) :
    (latch ll o s H).Sound (o.pad (rearrange s B)) univ := by
  refine ⟨neat ll o a,?_⟩
  intro i _ t _ j _
  obtain ⟨x,rfl,h⟩ := reverse_lock _ _ _ _ _ t
  rw [connection]
  simp only [front,rear,Board.pad,Matrix.of_apply,Board.unpack_place]
  cases p : o.unpack j with
  | none =>
    have d : j ≠ o.place (Track.endpt (prior ll s x)) := by
      rintro rfl
      rw [Board.unpack_place] at p
      contradiction
    rw [if_neg d]
    rfl
  | some y =>
    obtain rfl := (o.check _ _).mp p
    simp only [o.injective.eq_iff,Board.entry]
    exact singleton a h (follows ll s x a h) _

end Tips

end
end FastLDMI.Blocking.Tree.Tier
