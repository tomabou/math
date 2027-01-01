import FastLDMI.Blocking.Pipe.Tier.Projector

/-! Projection and profile costs with doubled local credit. -/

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



namespace Shadow
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

open Front Rewind
variable {i j : Fin N} {v₀ : Fin N → K}

theorem projection_cost (v : Permit θ N q C) (b : 0 < xs.length) (h : xs.length ≤ N)
    (d : Wall.height x n) (g : n*n ≤ L + N*q*(2*z+1))
    (l : Mosaic.Layout n ℓ N) (sheet : Sheet N) (R S : Finset (Fin N)) (a : ℕ) :
    (project θ l z x sheet R S a xs).cost +
      Wall.capital (2*C) N q (project θ l z x sheet R S a xs).value ≤
    Wall.capital (2*C) N q x + 2000*C*(ℓ*L) + 9500*C*(N*q*xs.length) := by
  have y := Cash.revise_price v b h d g l (left sheet R a xs) (right sheet R S a xs)
  have u := Nat.le_mul_of_pos_right N b
  have t := (Nat.le_mul_of_pos_right (N*xs.length) v.root_pos).trans
    (Nat.le_mul_of_pos_left _ v.charge)
  have r := Numeric.pack_cost xs
  simp only [project,Numeric.pack_value,MM.tabulate_uniform,MM.loopCost,left,right,callWith,
    fields,sendArgs,fetch1,pass1,store1,produce,returnArgs,test1,arith1] at y ⊢
  ring_nf at t y u ⊢
  omega

def clear (θ : MM.Kernels) (l : Mosaic.Layout n ℓ N) (z h a b : ℕ)
    (x : Data ℓ N K) (sheet : Sheet N) (R S : Finset (Fin N)) (u : Physical N K) :=
  if h=0 then Result.mk x (test1+produce 1) else
    let r := chop h u.table.pending
    let w := retable l x h [] a b
    let y := project θ l z w.value sheet R S a r.value.1
    Result.mk y.value (test1+fields 3+callWith 2+r.cost+formNode 0+callWith 6+w.cost+
      fields 2+callWith 9+y.cost+produce 1)


end Shadow

end
end FastLDMI.Blocking.Tree.Tier
