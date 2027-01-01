import FastLDMI.Blocking.Pipe.Tier.Front

/-! Fresh column installation preserves prior entries of the leading product. -/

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

theorem posted (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (u : Fin N) (w : Fin N → K) (i j : Fin N) (d : j ≠ u) :
    head l (Wall.post l x u w).value h i j = head l x h i j := by
  simp only [head,Wall.post,Function.update_apply]
  split
  · rename_i y
    rw [y,Wall.wipe,walk_value,←List.map_take,←walk_value,←Wall.wipe]
    rw [wipe_delta,if_neg d]
  rfl

theorem placed (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ix : List (Fin N)) (cols : List (Fin N → K)) (i j : Fin N) :
    j ∉ ix → head l (Wall.place l ix cols x).value h i j = head l x h i j := by
  intro d
  induction ix generalizing x cols with
  | nil => rfl
  | cons u us ih =>
    cases cols with
    | nil => rfl
    | cons v vs =>
      have b : j ≠ u ∧ j ∉ us := by simpa using d
      simp only [Wall.place]
      rw [ih _ _ b.2]
      exact posted _ _ _ _ _ _ _ b.1


end Front

end
end FastLDMI.Blocking.Tree.Tier
