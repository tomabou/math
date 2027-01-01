import FastLDMI.Blocking.Pipe.Tree.After

/-! Runtime filtering by a membership probe in the freshly live mask. -/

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

def awake (R : Finset (Fin N)) (ll : List (Group N K)) :=
  ll.filter (fun X => (X.probe R).value.isSome)

theorem awake_sublist (R : Finset (Fin N)) (ll : List (Group N K)) :
    (awake R ll).Sublist ll := List.filter_sublist

theorem awake_iff : X ∈ awake R ll ↔ X ∈ ll ∧ ∃ j ∈ X.band.via, j ∈ R := by
  simp only [awake,List.mem_filter,Option.isSome_iff_ne_none,ne_eq,Group.probe_none,
    not_disjoint_iff]
  exact and_congr_right fun _ => exists_congr fun _ => and_comm

def collectAwake (R : Finset (Fin N)) : List (Group N K) → Result (List (Group N K))
  | [] => ⟨[],readNode 0+produce 1⟩
  | X::l =>
    let a := collectAwake R l
    let v := X.probe R
    let c := readNode 2+callWith 2+a.cost+callWith 2+v.cost+readNode 1
    if v.value.isSome then ⟨X::a.value,c+formNode 2+produce 1⟩
    else ⟨a.value,c+produce 1⟩

theorem collectAwake_value (R : Finset (Fin N)) (ll : List (Group N K)) :
    (collectAwake R ll).value = awake R ll := by
  induction ll with
  | nil => rfl
  | cons X l ih =>
    rw [collectAwake,awake,List.filter_cons]
    simp only [ih,awake]
    split <;> rfl

theorem collectAwake_time (R : Finset (Fin N)) (ll : List (Group N K)) :
    (collectAwake R ll).cost ≤ 90*mass ll+8 := by
  induction ll with
  | nil => exact (show readNode 0 + produce 1 ≤ 8 by decide)
  | cons X l ih =>
    have h := X.probe_time R
    have e : 0 < X.size := Nat.succ_pos _
    simp only [collectAwake,mass_cons];split <;> scalar_charges

end
end FastLDMI.Blocking.Tree
