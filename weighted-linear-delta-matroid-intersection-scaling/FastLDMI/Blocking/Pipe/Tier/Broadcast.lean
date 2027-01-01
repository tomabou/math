import FastLDMI.Blocking.Pipe.Tier.RetableEntry

/-! A short projected change can be broadcast to all blocks without a local flush. -/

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



namespace Front
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

def bundleOf (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :=
  bundle (Change.left sheet R pkt) (Change.right sheet R S pkt)

def broadcast (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :=
  let x := tabulate (Bound.given N) (fun i => tabulate (Bound.given pkt.size) (fun j =>
    Result.mk (Change.left sheet R pkt i j) (6*fetch1+test1+pass1)))
  let y := tabulate (Bound.given pkt.size) (fun i => tabulate (Bound.given N) (fun j =>
    Result.mk (Change.right sheet R S pkt i j) (7*fetch1+2*test1+pass1)))
  let v := factors (Matrix.of x.value) (Matrix.of y.value)
  Result.mk v.value (fields 7+2*callWith 4+x.cost+y.cost+callWith 2+v.cost+produce 1)

@[simp] theorem bundleOf_size (sheet : Sheet N) (R S : Finset (Fin N))
    (pkt : Physical.Packet K N) : (bundleOf sheet R S pkt).length = pkt.size :=
  bundle_len _ _

theorem bundleOf_value (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N)
    (i j : Fin N) : delta (bundleOf sheet R S pkt) i j = Change.difference sheet R S pkt i j :=
  bundle_cell _ _ _ _

theorem sent (e : 0 < N) (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :
    (broadcast sheet R S pkt).value = bundleOf sheet R S pkt ∧
    (broadcast sheet R S pkt).cost ≤ 300*N*(pkt.size+1) := by
  have u := factors_time (Matrix.of (Change.left sheet R pkt)) (Matrix.of (Change.right sheet R S pkt))
  have h := Nat.le_mul_of_pos_left pkt.size e
  simp only [broadcast,MM.tabulate_uniform,factors_value]
  refine ⟨rfl,?_⟩
  simp only [MM.loopCost,fields,fetch1,produce,store1,test1,pass1,arith1,callWith,sendArgs,returnArgs]
  ring_nf at u h ⊢
  omega


end Front

end
end FastLDMI.Blocking.Tree.Tier
