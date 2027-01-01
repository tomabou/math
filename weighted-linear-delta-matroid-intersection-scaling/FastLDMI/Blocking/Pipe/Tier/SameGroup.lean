import FastLDMI.Blocking.Pipe.Tier.SheetDelta

/-! An internal lookup is suppressed in both frames. Its physical change vanishes as well. -/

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
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

variable {a c : Fin N} 
  (e₀ : Meeting sheet S ll b n p items u v g A B k q z₀ X)
  (d₀ : Drawn g A S ll X u v (sheetRaw sheet z₀) l₀ r₀ P i j)
  (w : Region g A S (zones (ll++[X])) s V)
  (τ : Turn A s V (occupied ll S P u v i j) p q z₀ z₁ pkt)
namespace Change
include e₀ d₀ w τ

theorem status (e : Route.Dual (sheetRaw sheet z₀) S P l₀ r₀ Z) :
    Active.After (sheetRaw sheet z₀) (sheetRaw sheet z₁) Z S (domain S ll) P
      (domain (S \ P) (idle P ll)) :=
  afterP e₀.visit.now d₀ e w τ
    (fun _ m => τ.stored (e₀.stock _ (mem_idle.mp m).1).stored)

omit w in
theorem base (l : a ∈ domain (S \ P) (idle P ll)) (m : Y ∈ idle P ll) (r : c ∈ Y.band.via) :
    A (rowAt S id (owner ll) a) ⬝ᵥ tint ll c +
      difference sheet (domain (S \ P) (idle P ll)) S pkt a c =
      Patch.corrected A pkt (rowAt S id (owner ll) a) ⬝ᵥ tint ll c := by
  have y := e₀.visit.now
  have t := TF.Band.mem r
  have h : c ∈ domain (S \ P) (idle P ll) \ S := mem_sdiff.mpr
    ⟨mem_union_right _ (label_iff.mpr ⟨_,m,r⟩),(mem_sdiff.mp (d₀.idle_support m r)).2⟩
  have n := (mem_idle.mp m).1
  rw [←y.rowAt ((mem_sdiff.mp (idle_subset _ _ _ l)).1)]
  apply selected τ.valid l h
  rw [y.column n t,y.placed.tint_eq y.le n t]
  exact (e₀.stock _ n).stored _ t

theorem internal (m : Y ∈ idle P ll) (r : c ∈ Y.band.via) (h : a ∈ Y.band.via) :
    difference sheet (domain (S \ P) (idle P ll)) S pkt a c = 0 := by
  have t : a ∈ domain (S \ P) (idle P ll) :=
    mem_union_right _ (label_iff.mpr ⟨_,m,h⟩)
  have v := base e₀ d₀ τ t m r
  have y : Y.band ∈ bands ll := List.mem_map.mpr ⟨_,(mem_idle.mp m).1,rfl⟩
  rw [d₀.via_row y h] at v
  have k := (d₀.unpicked m).trans (sdiff_subset_sdiff w.pairs Subset.rfl)
  obtain ⟨D,δ,b,π⟩ := τ.step.valid
  have u := agree_chain (d₀.retained m δ b) (π.sub k)
  have g := Patch.mv_eq u _ (d₀.member y).1.mem ((d₀.ready _ y).inside _ r).1
  exact add_eq_left.mp (v.trans g.symm)


end Change

end
end FastLDMI.Blocking.Tree.Tier
