import FastLDMI.Blocking.Pipe.Tree.RecoverSpec

/-! Idle groups have cap keys, and their old internal entries remain correct. -/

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

namespace Drawn
variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  (cert : Drawn g A S ll X u v F l₀ r₀ P i j)
include cert

theorem cap (m : Y ∈ Tree.idle P ll) :
    owner ll Y.cap = Y.band ∧
    Y.cap ∈ keySet (owner ll) (bands ll) (P \ S) ∧ Y.cap ∉ P \ S := by
  classical
  have y := mem_idle.mp m
  have h : Y.band ∈ bands ll := List.mem_map.mpr ⟨Y,y.1,rfl⟩
  have v := cert.owner _ h _ Y.at_cap
  refine ⟨v,mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩),?_⟩
  · rw [v];exact ⟨rfl,h,y.2.mono_left sdiff_subset⟩
  intro d
  have j := cert.position d
  rw [v] at j
  exact disjoint_left.mp y.2 (mem_sdiff.mp d).1 j

theorem retained (m : Y ∈ Tree.idle P ll) (o : Alt B)
    (h : Pivot A (pivotMask S P (casesOf ll) id u v i j) B) :
    Arms.Agree A B Y.site.zone := by
  obtain ⟨a,t,n⟩ := cert.cap m
  have b := cert.stable o h t n
  rw [a] at b
  exact b

theorem unpicked (m : Y ∈ Tree.idle P ll) :
    Y.site.zone ⊆ zones (ll++[X]) \ pivotMask S P (casesOf ll) id u v i j := by
  obtain ⟨a,t,n⟩ := cert.cap m
  have f := (cert.cut.old t n).untouched.trans (sdiff_subset_sdiff (cert.cut.sub _ t) Subset.rfl)
  rw [Route.indexSites,a] at f
  exact f

end Drawn

end
end FastLDMI.Blocking.Tree
