import FastLDMI.Blocking.Pipe.Tier.SequenceSpec

/-! Dense factor tables. A padded and then contracted thin product evaluates all tagged directions. -/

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

def basis (a : Fin t → Fin k → K) : Sq K k :=
  Matrix.of fun i j => if h : j.val < t then a ⟨j.val,h⟩ i else 0

def applyAll (A : Rect K N k) (a : Fin t → Fin k → K) : Rect K N t :=
  Matrix.of fun i j => A i ⬝ᵥ a j

def times (θ : MM.Kernels) (A : Rect K N k) (a : Fin t → Fin k → K) :=
  let e := tabulate (Bound.given k) (fun i => tabulate (Bound.given k) (fun j =>
    Result.mk (basis a i j) (test1+3*fetch1+pass1)))
  let w := thin θ.wide A (Matrix.of e.value)
  let y := tabulate (Bound.given N) (fun i => tabulate (Bound.given t) (fun j =>
    Result.mk (if h : j.val < k then w.value i ⟨_,h⟩ else 0) (test1+2*fetch1+pass1)))
  Result.mk (Matrix.of y.value)
    (callWith 2+e.cost+fetch1+callWith 3+w.cost+callWith 2+y.cost+produce 1)

theorem times_value (v : Price θ K k q C) (l : t ≤ k) (A : Rect K N k) (a : Fin t → Fin k → K) :
    (times θ A a).value = applyAll A a := by
  simp only [times,MM.tabulate_uniform,thin_eq v.good v.positive]
  apply Matrix.ext
  intro i j
  simp only [Matrix.of_apply,dif_pos (j.isLt.trans_le l),Matrix.mul_apply,applyAll,basis,
    dif_pos j.isLt,dotProduct]

theorem fee (v : Price θ K k q C) (h : k ≤ N) :
    thinFee θ.wide K N k ≤ 300*C*(N*k*q) := by
  have b : panelFee θ.wide K k + 3 ≤ 100*C*(k*k*q) := by
    have y := v.product
    have m := v.positive
    have t := Nat.le_mul_of_pos_right k m
    have o := (Nat.le_mul_of_pos_right (k*k) v.rate).trans (Nat.le_mul_of_pos_left _ v.fixed)
    simp only [panelFee,MM.loopCost,callWith,fields,sendArgs,produce,returnArgs,fetch1,pass1,store1]
    ring_nf at t o y ⊢
    omega
  have e := Nat.mul_le_mul_left (N/k+1) b
  have z := Nat.mul_le_mul_right (100*C*k*q) (panel_area h)
  have y := (Nat.le_mul_of_pos_right (N*k) v.rate).trans (Nat.le_mul_of_pos_left _ v.fixed)
  have x := Nat.le_mul_of_pos_right N v.positive
  simp only [thinFee,MM.loopCost,callWith,fields,sendArgs,produce,returnArgs,fetch1,pass1,store1,arith1]
  ring_nf at e z y x ⊢
  omega

end Sweep

end
end FastLDMI.Blocking.Tree.Tier
