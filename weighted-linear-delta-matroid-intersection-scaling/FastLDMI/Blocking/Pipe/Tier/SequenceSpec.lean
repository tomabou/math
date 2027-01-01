import FastLDMI.Blocking.Pipe.Tier.Sequence

/-! Global directional decomposition for a k by N matrix, with one square call per k columns. -/

namespace FastLDMI.Blocking.Tree.Tier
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


namespace Sweep
open Matrix
variable {B : Rect K k N} {A : Rect K N k} {H D G E : Sq K k}
  {i j : Fin N} {p : Fin k} {v : Fin k → K}
  {R : MM.Schur.Report K k k}

variable {mask₀ : Flags k} {is : List (Fin k)} {xs ys : List (Spot N k K)} {x₀ : Spot N k K}

def identity (K : Type) [Field K] (k : ℕ) :=
  tabulate (Bound.given k) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk (if i=j then (1:K) else 0) (test1+pass1)))

theorem identity_eq : identity K k =
    ⟨(1 : Sq K k),MM.loopCost k (MM.loopCost k 2)⟩ := by
  simp only [identity,MM.tabulate_uniform]
  rfl

def sketch (θ : MM.Kernels) (B : Rect K k N) :=
  let r := identity K k
  let z := run θ B (N/k+1) 0 (Matrix.of r.value)
  Result.mk z.value (arith1+callWith 1+r.cost+2*arith1+callWith 5+z.cost+produce 1)

theorem sketch_ok (v : Price θ K k q C) (B : Rect K k N) :
    Exact B 1 0 (sketch θ B).value := by
  simp only [sketch,identity_eq]
  exact run_ok v (initial B) (by
    rw [Nat.zero_add]
    exact ((Nat.div_lt_iff_lt_mul v.positive).mp (Nat.lt_succ_self _)).le)

theorem sketch_price (v : Price θ K k q C) (l : k ≤ N) (B : Rect K k N) :
    (sketch θ B).cost ≤ 1800*C*(N*k*q) := by
  have t := run_cost v B (Matrix.of (1 : Sq K k)) 0 (N/k+1)
  have u := Nat.mul_le_mul_right (650*C*k*q) (panel_area l)
  have b := v.positive
  have z := Nat.le_mul_of_pos_right k b
  have c := Nat.mul_le_mul_right k l
  have y := (Nat.le_mul_of_pos_right (N*k) v.rate).trans (Nat.le_mul_of_pos_left _ v.fixed)
  simp only [sketch,identity_eq,callWith,fields,sendArgs,fetch1,pass1,store1,produce,
    returnArgs,test1,arith1,MM.loopCost]
  ring_nf at t u z c y ⊢
  omega


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
