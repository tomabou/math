import FastLDMI.Blocking.Pipe.Tier.Copy

/-! Transferring the exact archive and all row labels through a partial-pivot substitution. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Latch (Fin N)}
variable {quota acc : ℕ} {f : Forecast N K} {y : Stack N K} {r₁ : Authority N K}
variable {l : Mosaic.Layout n ℓ N} {table table₀ : Wall.Data ℓ N K}
    {sheet : Sheet N} {items : List (Record N K)}
namespace Ledger
open Front Rewind


variable (hab : Habitat g A B k p q z₀ S ll b)
include hab

theorem copy_resident (e : Arms.Agree A B₁ (S ∪ zones ll)) (r : Residency A S ll p c b F T) :
    Residency B₁ S ll p c b F T := by
  obtain ⟨old,new,y,v,w,h,m⟩ := r.split
  have k : old ⊆ ll := by rw [y];exact List.subset_append_left ..
  refine ⟨old,new,y,v,w,h,?_,?_⟩
  · intro X a i d j u
    exact (m.source _ a _ d _ u).trans (step_dot hab e (k a) d (mem_union_left _ u))
  intro X a i d Y m₀ j u
  rw [m.site _ a _ d _ m₀ _ u, step_dot hab e (k a) d (base hab (k m₀))]

theorem same_cut (e : Arms.Agree A B₁ (S ∪ zones ll)) (m : X ∈ ll)
    (d : i ∈ X.band.via) (y : Port S ll j u) :
    cut B₂ A u X i = cut B₂ B₁ u X i := by
  have r : u ∈ S ∪ zones ll := by
    cases y with
    | source a => exact mem_union_left _ a
    | via a y => exact base hab a
  unfold cut
  rw [step_dot hab e m (TF.Band.mem d) r]

theorem copy_current (e : Arms.Agree A B₁ (S ∪ zones ll))
    (r : Current l table h a t c B₂ A S ll) :
    Current l table h a t c B₂ B₁ S ll := by
  refine ⟨r.ages,r.last,?_,?_,r.late⟩
  · intro X m j v Y n i u y z
    rw [←same_cut hab e m v (.via n u)]
    exact r.lower _ m _ v _ n _ u y z
  intro X m j v x i u y z
  exact (r.read _ m _ v x _ _ y z).trans (same_cut hab e m v y)


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
