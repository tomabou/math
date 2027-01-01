import FastLDMI.Blocking.Pipe.Tree.Demand

/-! Distinct group numbers, disjoint label requests and their aggregate sizes. -/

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

variable {j₀ j₁ : RequestArm N K}

theorem demand_info (a : j₀ ∈ demands P ll) :
    j₀.group ∈ ll ∧ j₀.key ∈ P ∧ j₀.key ∈ j₀.group.band.via := by
  obtain ⟨m,d⟩ := demand_iff.mp a
  exact ⟨m,(Group.probe_some d).symm⟩

theorem demand_bound (P : Finset (Fin N)) (ll : List (Group N K)) :
    mass ((demands P ll).map RequestArm.group) ≤ mass ll := by
  have t := ((demand_sub P ll).map Group.size).sum_le_sum fun _ _ => Nat.zero_le _
  simpa only [mass,List.map_reverse,List.sum_reverse] using t

theorem Placed.demand_eq (h : Placed p b ll) (w : b ≤ N)
    (a : j₀ ∈ demands P ll) (d : j₁ ∈ demands P ll) (e : j₀.key = j₁.key) :
    j₀ = j₁ := by
  obtain ⟨x,_,m⟩ := demand_info a
  obtain ⟨y,_,n⟩ := demand_info d
  rw [e] at m
  have g := h.same w x y (TF.Band.mem m) (TF.Band.mem n)
  cases j₀;cases j₁;exact RequestArm.mk.injEq _ _ _ _ |>.mpr ⟨e,g⟩

theorem Placed.distinct_demands (h : Placed p b ll) (w : b ≤ N) (P : Finset (Fin N)) :
    ((demands P ll).map RequestArm.key).Nodup := by
  refine List.Nodup.map_on (fun _ a _ d h₀ => h.demand_eq w a d h₀) ?_
  exact List.Nodup.of_map RequestArm.group ((demand_sub P ll).nodup (by simpa using h.nodup))

end
end FastLDMI.Blocking.Tree
