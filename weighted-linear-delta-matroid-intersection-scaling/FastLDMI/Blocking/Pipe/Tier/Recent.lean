import FastLDMI.Blocking.Pipe.Tier.Chop

/-! Apply corrections only to columns and rows opened since a chosen checkpoint. -/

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

def crossing (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (ix : List (Fin N)) :=
  let a := tabulate (Bound.given N) fun j =>
    let v := Setup.fill (adjust l x h ys j) (x.base j) ix
    Result.mk v.value (callWith 3+2*fetch1+v.cost+produce 1)
  let b := Setup.fill (fun j => tabulate (Bound.given N) (adjust l x h ys j)) a.value ix
  Result.mk b.value (callWith 2+a.cost+callWith 3+b.cost+produce 1)

theorem crossed (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (ix : List (Fin N)) (j i : Fin N) :
    (crossing l x h ys ix).value j i = if i ∈ ix ∨ j ∈ ix then
      x.base j i + head l x h i j - delta ys i j else x.base j i := by
  have v := MM.tabulate_spec (Bound.given N) (adjust l x h ys j)
    (fun i => (adjusted l x h ys j i).2)
  have a (j : Fin N) := fill_time (adjust l x h ys j) (x.base j) ix
    (fun i => (adjusted l x h ys j i).2)
  have b (j : Fin N) : callWith 3+2*fetch1+
      (Setup.fill (adjust l x h ys j) (x.base j) ix).cost+produce 1 ≤
      callWith 3+2*fetch1+(ix.length*(120*(h+ys.length+1)+30)+6)+produce 1 := by
    have := a j
    omega
  have c := MM.tabulate_spec (Bound.given N)
    (fun j => Result.mk (Setup.fill (adjust l x h ys j) (x.base j) ix).value
      (callWith 3+2*fetch1+(Setup.fill (adjust l x h ys j) (x.base j) ix).cost+produce 1)) b
  simp only [crossing,c.1,fill_sparse,v.1]
  by_cases m : j ∈ ix <;> simp [m,fill_sparse,(adjusted ..).1]


end Front

end
end FastLDMI.Blocking.Tree.Tier
