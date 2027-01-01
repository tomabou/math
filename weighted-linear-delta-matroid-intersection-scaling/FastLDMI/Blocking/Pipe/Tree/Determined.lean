import FastLDMI.Blocking.Pipe.Tree.DemandBound

/-! Identification of requested positions from an optimal support. -/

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

abbrev Drawn (g : Fin N → Fin N) (A : Sq K N) (S : Finset (Fin N)) (ll : List (Group N K))
    (X : Group N K) (u v : Fin N) (F : Table N K) (l r : Fin N → K)
    (P : Finset (Fin N)) (i j : Fin N) :=
  Picked g A (zones (ll++[X])) u v (bands ll) (tint ll) (casesOf ll) id (owner ll)
    F S (domain S ll) l r P i j

namespace Drawn
variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  (cert : Drawn g A S ll X u v F l₀ r₀ P i j)
include cert

theorem single (m : Y ∈ ll) (r : Fin N) (h : r ∈ Y.band.via) (a : r ∈ P) :
    (Y.probe P).value = some r := by
  obtain ⟨t,z⟩ := Group.probe_not_none h a
  have t₀ : Y.band ∈ bands ll := List.mem_map.mpr ⟨Y,m,rfl⟩
  have q := (Group.probe_some z).1
  have e := cert.members _ t₀ h
  have w := cert.members _ t₀ q
  have ht : t ∈ P \ S := mem_sdiff.mpr ⟨(Group.probe_some z).2,(mem_sdiff.mp w).2⟩
  have hr : r ∈ P \ S := mem_sdiff.mpr ⟨a,(mem_sdiff.mp e).2⟩
  have u := cert.inject cert.best (mem_union_left _ ht) (mem_union_left _ hr)
    ((cert.owner _ t₀ _ (TF.Band.mem q)).trans (cert.owner _ t₀ _ (TF.Band.mem h)).symm)
  rwa [← u]

end Drawn

end
end FastLDMI.Blocking.Tree
