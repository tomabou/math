import FastLDMI.Blocking.Pipe.Tree.Roster

/-! Membership and total work of a group partition. -/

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

theorem divide_time (P : Finset (Fin N)) (ll : List (Group N K)) :
    (divide P ll).cost ≤ 100*mass ll+10 := by
  induction ll with
  | nil => simp only [divide,mass_nil];scalar_charges
  | cons X l ih =>
    have h := X.probe_time P
    have y : 0 < X.size := Nat.succ_pos _
    simp only [divide,mass_cons]
    split <;> scalar_charges

theorem roster_time (P : Finset (Fin N)) (ll : List (Group N K)) :
    (divide P ll.reverse).cost ≤ 100*mass ll+10 := by
  simpa [mass] using divide_time P ll.reverse

theorem idle_sublist (P : Finset (Fin N)) (ll : List (Group N K)) :
    (idle P ll).Sublist ll := List.filter_sublist

theorem mem_idle : X ∈ idle P ll ↔ X ∈ ll ∧ Disjoint P X.band.via := by
  simp only [idle,List.mem_filter,Option.isNone_iff_eq_none,Group.probe_none]

variable {r : RequestArm N K}

theorem demand_iff : r ∈ demands P ll ↔
    r.group ∈ ll ∧ (r.group.probe P).value = some r.key := by
  constructor
  · intro h
    obtain ⟨X,m,e⟩ := List.mem_filterMap.mp h
    rw [request] at e
    rcases Option.map_eq_some_iff.mp e with ⟨i,t,rfl⟩
    exact ⟨List.mem_reverse.mp m,t⟩
  rintro ⟨m,t⟩
  refine List.mem_filterMap.mpr ⟨r.group,List.mem_reverse.mpr m,?_⟩
  rw [request,t];rfl

theorem demand_sub (P : Finset (Fin N)) (ll : List (Group N K)) :
    ((demands P ll).map RequestArm.group).Sublist ll.reverse := by
  unfold demands
  generalize ll.reverse = ys
  induction ys with
  | nil => exact .slnil
  | cons X l ih =>
    cases e : (X.probe P).value <;> simp [List.filterMap_cons,request,e]
    · exact .cons _ ih
    exact ih

end
end FastLDMI.Blocking.Tree
