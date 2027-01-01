import FastLDMI.Blocking.Pipe.Tier.PadOrder

/-! Evaluate both sides of a directional factorization and assemble an indexed block update. -/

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

theorem times_price (v : Price θ K k q C) (l : t ≤ k) (h : k ≤ N)
    (A : Rect K N k) (a : Fin t → Fin k → K) :
    (times θ A a).cost ≤ 480*C*(N*k*q) := by
  have x := fee v h
  have y := (Nat.le_mul_of_pos_right (N*k) v.rate).trans (Nat.le_mul_of_pos_left _ v.fixed)
  have d := v.positive
  have z := Nat.le_mul_of_pos_right N d
  have w := Nat.mul_le_mul_right k h
  have u := Nat.mul_le_mul_left N l
  simp only [times,MM.tabulate_uniform,thin_eq v.good v.positive,MM.loopCost,callWith,fields,
    sendArgs,produce,returnArgs,fetch1,pass1,store1,arith1,test1]
  ring_nf at x y z w u ⊢
  omega

structure Tagged (N t : ℕ) (K : Type) where
  labels : Fin t → Fin N
  front : Rect K N t
  back : Rect K t N

def draft (A : Rect K N k) (B : Rect K k N) (xs : List (Spot N k K)) : Tagged N xs.length K :=
  ⟨fun i => (xs.get i).pos,applyAll A (fun i => (xs.get i).dir),
    (applyAll Bᵀ (fun i => (xs.get i).back))ᵀ⟩

def render (θ : MM.Kernels) (A : Rect K N k) (B : Rect K k N)
    (xs : List (Spot N k K)) : Result (Tagged N xs.length K) :=
  let w := pack xs
  let t := tabulate (Bound.given xs.length) (fun i => Result.mk (w.value i).pos (2*fetch1))
  let l := times θ A (fun i => (w.value i).dir)
  let r := times θ Bᵀ (fun i => (w.value i).back)
  ⟨⟨t.value,l.value,r.valueᵀ⟩,callWith 1+w.cost+fields 2+callWith 2+t.cost+
    2*callWith 3+l.cost+r.cost+2*pass1+produce 3⟩

theorem Exact.size (x : Exact B H m xs) : xs.length ≤ k :=
  x.short.trans ((Matrix.rank_le_card_width _).trans_eq <| Fintype.card_fin _)

theorem render_eq (v : Price θ K k q C) (l : xs.length ≤ k)
    (A : Rect K N k) (B : Rect K k N) :
    (render θ A B xs).value = draft A B xs := by
  simp only [render,pack_value,MM.tabulate_uniform,times_value v l];rfl


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
