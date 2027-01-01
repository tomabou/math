import FastLDMI.Blocking.Pipe.Tier.Recent

/-! Scalar upper bound for the late-label correction. -/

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

theorem crossing_cost (e : 0 < N) (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (ix : List (Fin N)) :
    (crossing l x h ys ix).cost ≤ 600*N*((h+ys.length+1)*ix.length+1) := by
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
  have v (j : Fin N) := MM.tabulate_spec (Bound.given N) (adjust l x h ys j)
    (fun i => (adjusted l x h ys j i).2)
  have o := c.2
  have w := fill_time (fun j => tabulate (Bound.given N) (adjust l x h ys j))
    (tabulate (Bound.given N)
      (fun j => Result.mk (Setup.fill (adjust l x h ys j) (x.base j) ix).value
        (callWith 3+2*fetch1+(Setup.fill (adjust l x h ys j) (x.base j) ix).cost+produce 1))).value
    ix (fun j => (v j).2)
  have r := Nat.le_mul_of_pos_left ix.length e
  simp only [crossing,MM.loopCost,fields,callWith,fetch1,produce,sendArgs,pass1,returnArgs,store1] at o w ⊢
  ring_nf at o w r ⊢
  omega


end Front

end
end FastLDMI.Blocking.Tree.Tier
