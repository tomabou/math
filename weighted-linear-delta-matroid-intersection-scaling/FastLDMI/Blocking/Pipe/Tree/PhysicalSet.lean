import FastLDMI.Blocking.Pipe.Tree.Reserve

/-! Physical support is implicit in the active stack. -/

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

def zones (ll : List (Group N K)) : Finset (Fin N) :=
  ll.foldr (fun X S => X.site.zone ∪ S) ∅

@[simp] theorem zones_nil : zones ([] : List (Group N K)) = ∅ := rfl

@[simp] theorem zones_cons : zones (X::ll) = X.site.zone ∪ zones ll := rfl

@[simp] theorem zones_append : zones (ll++rr) = zones ll ∪ zones rr := by
  induction ll with
  | nil => simp
  | cons X l ih => rw [List.cons_append,zones_cons,zones_cons,ih,union_assoc]

theorem mem_zones : u ∈ zones ll ↔ ∃ X ∈ ll, u ∈ X.site.zone := by
  induction ll with
  | nil => simp
  | cons X l ih => rw [zones_cons,mem_union,ih];simp

@[simp] theorem sites_nil : sites ([] : List (Group N K)) = [] := rfl

@[simp] theorem sites_cons : sites (X::ll) = X.site::sites ll := rfl

@[simp] theorem sites_append : sites (ll++rr) = sites ll ++ sites rr := List.map_append

theorem region_bands (ll : List (Group N K)) : Route.region (bands ll) = zones ll := by
  ext u
  simp [Route.region_iff,bands,Group.band,mem_zones]

theorem sites_bands (ll : List (Group N K)) : Arms.TF.sites (bands ll) = sites ll := by
  simp [sites,bands,TF.sites,Group.band,Function.comp_def]

theorem zones_eq (m : March g A S (sites ll) T) : S = zones ll ∪ T := by
  induction ll generalizing S with
  | nil => simpa using m.last
  | cons X l ih =>
    obtain ⟨W,_,e,_,c⟩ := m.step
    rw [zones_cons,e,ih c,union_assoc]

theorem at_end (m : March g A S (sites ll) ∅) : S = zones ll := by simpa using zones_eq m

end
end FastLDMI.Blocking.Tree
