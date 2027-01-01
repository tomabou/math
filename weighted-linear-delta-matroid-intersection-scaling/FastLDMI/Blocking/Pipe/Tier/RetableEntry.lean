import FastLDMI.Blocking.Pipe.Tier.RetableTime

/-! Exact cell formula. Earlier intersecting rows may use any factorization with the same product. -/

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

theorem retable_cell (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (v : a ≤ b) (d : b ≤ N) (i j : Fin N) :
    Wall.cell l (retable l x h ys a b).value j i =
      if (a ≤ i.val ∧ i.val < b) ∨ (a ≤ j.val ∧ j.val < b) then Wall.cell l x j i
      else Wall.cell l (bottom x h) j i + delta ys i j := by
  rw [retabled,lift_cell,←split l x h i j]
  simp only [Wall.cell,crossed,mem_ids v d]
  split
  · unfold bottom;dsimp;abel
  rfl

theorem retable_head (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (a b : ℕ) (i j : Fin N) :
    head l (retable l x h ys a b).value ys.length i j = delta ys i j := by
  rw [retabled]
  simp only [head,lift,List.take_left]

theorem retable_size (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (a b : ℕ) (p : Fin ℓ) :
    ((retable l x h ys a b).value.pending p).length =
      ys.length + ((x.pending p).length - h) := by
  rw [retabled]
  simp only [lift,bottom,List.length_append,List.length_drop]

theorem retable_cap (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ys : List (Stroke N K)) (a b C q : ℕ) :
    Wall.capital C N q (bottom (retable l x h ys a b).value ys.length) =
      Wall.capital C N q (bottom x h) := by
  simp only [Wall.capital,Wall.mass,bottom,List.length_drop,retable_size,Nat.add_sub_cancel_left]


end Front

end
end FastLDMI.Blocking.Tree.Tier
