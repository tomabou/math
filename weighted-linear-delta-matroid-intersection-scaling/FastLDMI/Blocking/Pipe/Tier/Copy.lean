import FastLDMI.Blocking.Pipe.Tier.Adding

/-! Residual matrix agreement suffices for the entire open DFS stack. -/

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

omit hab in
theorem zone_sub (x : X ∈ ll) : X.site.zone ⊆ S ∪ zones ll :=
  fun _ m => mem_union_right _ (mem_zones.mpr ⟨X,x,m⟩)

theorem base (d : X ∈ ll) : X.site.pivot ∈ S ∪ zones ll :=
  zone_sub d (hab.stock _ d).suits.flag.active.mem

theorem step_dot (e : Arms.Agree A B₁ (S ∪ zones ll)) (m : X ∈ ll) (d : i ∈ X.band.full)
    (r : j ∈ S ∪ zones ll) : A j ⬝ᵥ X.vector i = B₁ j ⬝ᵥ X.vector i := by
  have f := (hab.stock _ m).suits
  have y : Supp X.site.zone (X.vector i) := by
    rcases mem_insert.mp d with u|u
    · rw [show i = X.cap from u,Group.vector,Group.unknown]
      intro w h
      have r : w ≠ X.site.pivot := fun e => h (e.symm ▸ f.flag.active.mem)
      simp [Arms.Site.base,Star.unitVec,r,r.symm]
    exact (Suits.interior f ((hab.placed.limits _ m).2.trans hab.le) u).1
  rw [dotProduct_comm,dotProduct_comm (B₁ j)]
  exact Arms.support_dot (y.mono (zone_sub m)) (e j r)

theorem copy_habitat (z : Alt B₁) (e : Arms.Agree A B₁ (S ∪ zones ll))
    (v : z₁.coeff = z₀.coeff) (h : Arrayed z₁ B₁ p q) :
    Habitat g B₁ B k p q z₁ S ll b := by
  refine ⟨hab.clean.congr z (e.sub subset_union_right),hab.chain.congr (e.sub subset_union_right),
    hab.alt,hab.physical,hab.disjoint,h,hab.stock.transfer z (fun _ m => e.sub (zone_sub m)) ?_,
    hab.placed,hab.le,hab.height,hab.rank⟩
  intro Y m j h i
  rw [v]
  exact (hab.stock _ m).stored _ h i


end Ledger

end
end FastLDMI.Blocking.Tree.Tier
