import FastLDMI.Blocking.Pipe.Tree.Determined

/-! The public pivot support and the local requests agree exactly. -/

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

theorem demand (r : RequestArm N K) (m : r ∈ demands P ll) :
    r.key ∈ P \ S ∧ owner ll r.key = r.group.band ∧ r.key ∈ r.group.band.via := by
  obtain ⟨a,d,h⟩ := demand_info m
  have t : r.group.band ∈ bands ll := List.mem_map.mpr ⟨_,a,rfl⟩
  exact ⟨mem_sdiff.mpr ⟨d,(mem_sdiff.mp (cert.members _ t h)).2⟩,
    cert.owner _ t _ (TF.Band.mem h),h⟩

theorem keys : ((demands P ll).map RequestArm.key).toFinset = P \ S := by
  ext t
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨r,h,rfl⟩
    exact (cert.demand r h).1
  intro m
  obtain ⟨Y,y,q⟩ := identify (cert.area m)
  have h := cert.position m
  rw [← q] at h
  exact ⟨⟨t,Y⟩,demand_iff.mpr ⟨y,cert.single y t h (mem_sdiff.mp m).1⟩,rfl⟩

theorem selected_eq (r : RequestArm N K) (m : r ∈ demands P ll) :
    Restore.selected (pivotMask S P (casesOf ll) id u v i j) r.group.site = casesOf ll r.key := by
  obtain ⟨d,e,_⟩ := cert.demand r m
  have h := cert.chosen (mem_union_left _ d) d
  rw [indexSites,e] at h
  exact h

end Drawn

end
end FastLDMI.Blocking.Tree
