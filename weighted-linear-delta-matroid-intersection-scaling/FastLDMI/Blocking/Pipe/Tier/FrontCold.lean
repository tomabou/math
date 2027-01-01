import FastLDMI.Blocking.Pipe.Tier.Reshelve

/-! Preservation of zero rows through fresh-column writes. -/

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

theorem placed_zero (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ)
    (ix : List (Fin N)) (cols : List (Fin N → K)) (i j : Fin N)
    (a : head l x h i j = 0) :
    head l (Wall.place l ix cols x).value h i j = 0 := by
  induction ix generalizing x cols with
  | nil => exact a
  | cons u us ih =>
    cases cols with
    | nil => exact a
    | cons v vs =>
      apply ih
      by_cases d : j=u
      · subst j
        simp only [head,Wall.post,Function.update_self,Wall.wipe,walk_value,←List.map_take]
        rw [←walk_value,←Wall.wipe,wipe_delta,if_pos rfl]
      rw [posted _ _ _ _ _ _ _ d,a]

theorem same_mass {x y : Data ℓ N K} (h : ℕ) (u : ∀ p, (x.pending p).length = (y.pending p).length) :
    Wall.mass (bottom x h) = Wall.mass (bottom y h) := by
  simp only [Wall.mass,bottom,List.length_drop,u]

theorem lifted_money (x : Data ℓ N K) (ys : List (Stroke N K)) (h : ℕ) (C q : ℕ) :
    Wall.capital C N q (bottom (lift x ys) (ys.length+h)) = Wall.capital C N q (bottom x h) := by
  rw [lifted_bot]


end Front

end
end FastLDMI.Blocking.Tree.Tier
