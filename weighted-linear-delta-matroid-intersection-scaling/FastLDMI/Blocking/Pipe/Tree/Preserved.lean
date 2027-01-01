import FastLDMI.Blocking.Pipe.Tree.FlipPrice

/-! Old groups that were not touched still have their stored interiors and evaluations. -/

namespace FastLDMI.Blocking.Tree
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

theorem agree_trans (h : Arms.Agree A B S) (v : Arms.Agree B B₁ S) : Arms.Agree A B₁ S :=
  fun _ m _ n => (h _ m _ n).trans (v _ m _ n)

theorem Stock.subset (h : Stock g A B k p z₀ ll) (w : rr ⊆ ll) :
    Stock g A B k p z₀ rr := fun _ t => h _ (w t)

theorem Stock.transfer (f : Stock g A B k p z₀ ll) (z : Alt B₁)
    (e : ∀ Y ∈ ll, Arms.Agree A B₁ Y.site.zone)
    (v : ∀ Y ∈ ll, Y.Stored z₁) : Stock g B₁ B k p z₁ ll := by
  intro Y m
  have t := f Y m
  exact ⟨t.suits.congr z (e Y m),agree_trans (e Y m).symm t.agree,t.support,v Y m⟩

theorem Drawn.keep (w : Drawn g A S ll X u v F l₀ r₀ P i j)
    (y : Flipped A (pivotMask S P (casesOf ll) id u v i j) p q z₀ z₁ pkt)
    (h : Stock g A B k p z₀ ll) :
    Stock g (Patch.corrected A pkt) B k p z₁ (idle P ll) := by
  have a := h.subset (idle_sublist P ll).subset
  exact a.transfer y.alt (fun _ m => w.retained m y.alt y.pivot)
    (fun _ m => y.stored (a _ m).stored)

theorem Drawn.flipped (w : Drawn g A S ll X u v F l₀ r₀ P i j)
    (y : Flipped A (pivotMask S P (casesOf ll) id u v i j) p q z₀ z₁ pkt) :
    Arms.Clean g (Patch.corrected A pkt)
      (zones (ll++[X]) \ pivotMask S P (casesOf ll) id u v i j) :=
  w.clean_after y.alt y.pivot

end
end FastLDMI.Blocking.Tree
