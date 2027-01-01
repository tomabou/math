import FastLDMI.Blocking.Pipe.Tier.RecentBill

/-! In-place replacement of an epoch suffix above the paid local queues. -/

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

def resplice (h : ℕ) (ys : List (Stroke N K)) (x : Data ℓ N K) (lane : Fin ℓ) :=
  let r := chop h (x.pending lane)
  let v := concat ys r.value.2
  Result.mk v.value (fields 2+fetch1+callWith 2+r.cost+fields 2+callWith 2+v.cost+produce 1)

theorem spliced (h : ℕ) (ys : List (Stroke N K)) (x : Data ℓ N K) (lane : Fin ℓ) :
    (resplice h ys x lane).value = ys ++ (x.pending lane).drop h ∧
    (resplice h ys x lane).cost ≤ 120*(h+ys.length+1) := by
  obtain ⟨e,v⟩ := chopped h (x.pending lane)
  have t := concat_cost ys ((x.pending lane).drop h)
  simp only [resplice,e,concat_value]
  exact ⟨trivial,by scalar_charges⟩

def retable (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (a b : ℕ) :=
  let v := tabulate (Bound.given ℓ) (resplice h ys x)
  let i := ids N a b
  let r := crossing l x h ys i.value
  Result.mk (Wall.Data.mk r.value v.value)
    (callWith 2+v.cost+arith1+callWith 3+i.cost+callWith 5+r.cost+produce 2)

theorem retabled (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (a b : ℕ) :
    (retable l x h ys a b).value =
      lift ⟨(crossing l x h ys (ids N a b).value).value,(bottom x h).pending⟩ ys := by
  have w := MM.tabulate_spec (Bound.given ℓ) (resplice h ys x)
    (fun i => (spliced h ys x i).2)
  simp only [retable,w.1,(spliced ..).1,lift,bottom]


end Front

end
end FastLDMI.Blocking.Tree.Tier
