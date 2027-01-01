import FastLDMI.Blocking.Pipe.Tree.JobParts

/-! Potential split and retention bounds for all groups in a period. -/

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

theorem reserve_sublist (h : ll.Sublist rr) : reserve ll ≤ reserve rr :=
  (h.map (fun X : Group N K => stake X.size)).sum_le_sum fun _ _ => Nat.zero_le _

theorem mass_sublist (h : ll.Sublist rr) : mass ll ≤ mass rr :=
  (h.map Group.size).sum_le_sum fun _ _ => Nat.zero_le _

theorem split_reserve (P : Finset (Fin N)) (ll : List (Group N K)) :
    reserve (idle P ll) + jobStake (demands P ll) = reserve ll := by
  induction ll with
  | nil => rfl
  | cons X ll ih =>
    cases h : (X.probe P).value with
    | none =>
      simp [idle,jobStake,demands,List.filter_cons,List.reverse_cons,List.filterMap_append,
        request,h,List.filterMap_cons] at ih ⊢
      omega
    | some u =>
      simp [idle,jobStake,demands,List.filter_cons,List.reverse_cons,List.filterMap_append,
        request,h,List.filterMap_cons] at ih ⊢
      omega

theorem idle_reserve (P R : Finset (Fin N)) (ll : List (Group N K)) :
    reserve (awake R (idle P ll)) + jobStake (demands P ll) ≤ reserve ll := by
  rw [← split_reserve P ll]
  exact Nat.add_le_add_right (reserve_sublist (awake_sublist ..)) _

@[simp] theorem jobSize_cons : jobSize (a₀::as₀) = a₀.group.size + jobSize as₀ := by
  simp [jobSize]

@[simp] theorem jobStake_cons : jobStake (a₀::as₀) = stake a₀.group.size + jobStake as₀ := by
  simp [jobStake]

@[simp] theorem jobZones_cons : jobZones (a₀::as₀) = a₀.group.site.zone ∪ jobZones as₀ := rfl

theorem jobs_cost (a : List (RequestArm N K)) : jobSize a ≤ jobStake a := mass_cost _

end
end FastLDMI.Blocking.Tree
