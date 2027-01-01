import FastLDMI.Blocking.Pipe.Tree.PhysicalSet

/-! Restricting a march after removing the last component. -/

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

theorem zones_whole (m : March g A S (sites ll) T) : Whole g (zones ll) := by
  intro i n j eq
  obtain ⟨X,h,z⟩ := mem_zones.mp n
  exact mem_zones.mpr ⟨X,h,(m.member (List.mem_map.mpr ⟨X,h,rfl⟩)).1.whole i z _ eq⟩

theorem zones_disjoint (m : March g A S (sites ll) T) : Disjoint (zones ll) T := by
  apply disjoint_left.mpr
  intro i n z
  obtain ⟨X,h,v⟩ := mem_zones.mp n
  exact disjoint_left.mp (m.member (List.mem_map.mpr ⟨X,h,rfl⟩)).2.2 v z

theorem clip (m : March g A S (sites ll) T) : March g A (zones ll) (sites ll) ∅ := by
  induction ll generalizing S with
  | nil => exact .nil _
  | cons X l ih =>
    obtain ⟨V,p,_,a,b⟩ := m.step
    exact .cons p rfl (a.restrict Subset.rfl (by rw [zones_eq b];exact subset_union_left)) (ih b)

theorem pop (m : March g A S (sites (ll++[X])) ∅) :
    March g A S (sites ll) X.site.zone := by
  rw [sites_append] at m
  obtain ⟨T,p,r⟩ := m.split
  rwa [show X.site.zone = T from by simpa using (at_end r).symm]

theorem replaceTail (m : March g A S (sites (ll++[X])) ∅) (v : March g A X.site.zone (sites rr) ∅) :
    March g A S (sites (ll++rr)) ∅ := by rw [sites_append];exact (pop m).join v

theorem clip_clean (f : Arms.Clean g A S) (m : March g A S (sites ll) T) :
    Arms.Clean g A (zones ll) :=
  f.restrict (by rw [zones_eq m];exact subset_union_left) (zones_whole m)

end
end FastLDMI.Blocking.Tree
