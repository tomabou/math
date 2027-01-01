import FastLDMI.Blocking.Pipe.Tree.FetchArm

/-! Actual sparse concatenation of the selected supports. -/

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

def bundleWork (xs ys : List (Fin N)) (t n : ℕ) :=
  readNode 2+callWith 1+t+callWith 1+n+callWith 2+(concat xs ys).cost+produce 1

inductive GatherArms : List (RequestArm N K) → List (Fin N) → ℕ → Prop
  | nil : GatherArms [] [] (readNode 0+produce 1)
  | cons {a as₀ xs ys t n} : FetchArm a xs t → GatherArms as₀ ys n →
      GatherArms (a::as₀) (concat xs ys).value (bundleWork xs ys t n)

theorem GatherArms.same (a : GatherArms as₀ xs t) (b : GatherArms as₀ ys n) :
    xs = ys ∧ t = n := by
  induction a generalizing ys n with
  | nil => cases b;exact ⟨rfl,rfl⟩
  | cons v _ ih =>
    cases b with
    | cons d y =>
      obtain ⟨rfl,rfl⟩ := v.same d
      obtain ⟨rfl,rfl⟩ := ih y
      exact ⟨rfl,rfl⟩

def collectRate (k N : ℕ) := (TF.rate k+250)*(N+1)

theorem bundle_time (x : xs.length ≤ N) (y : t ≤ TF.rate k*X.size^2 + 100)
    (p : X.bound ≤ N) (v : n ≤ collectRate k N * m + 10) :
    bundleWork xs ys t n ≤ collectRate k N * (X.size+m)+10 := by
  have h := concat_cost xs ys
  have e : X.size ≤ N := by unfold Group.bound at p;omega
  have q : N+1 ≤ (N+1)*X.size := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have l := Nat.mul_le_mul_left (TF.rate k) (Nat.mul_le_mul_right X.size e)
  unfold collectRate at v ⊢
  unfold bundleWork
  ring_nf at l v y q ⊢
  scalar_charges

end
end FastLDMI.Blocking.Tree
