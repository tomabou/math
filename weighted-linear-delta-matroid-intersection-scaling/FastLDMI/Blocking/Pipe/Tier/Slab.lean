import FastLDMI.Blocking.Pipe.Tier.RenderOrder

/-! Filtering by the block containing the tag keeps exactly the needed part of the product. -/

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

variable {l : Mosaic.Layout n ℓ N}

theorem valid_term (x : Exact B 1 0 xs) (e : l.block i = l.block j)
    (y : ∀ c, c < i → (A*B) i c = 0) (t : Fin xs.length) :
    let h := draft A B xs
    Wall.change l h.labels h.front h.back j i t = h.front i t * h.back t j := by
  dsimp only
  rw [Wall.change,back_eq]
  split
  · rfl
  next d =>
    have f := x.safe _ (xs.get_mem t)
    rcases lt_or_ge j (xs.get t).pos with b|b
    · rw [f.1 j b,mul_zero]
    have a : (xs.get t).pos < i := by
      by_contra! r
      have m : l.block (xs.get t).pos ≤ l.block j :=
        b.eq_or_lt.elim (fun h => (congrArg l.block h).le) l.earlier
      have n : l.block i ≤ l.block (xs.get t).pos :=
        r.eq_or_lt.elim (fun h => (congrArg l.block h).le) l.earlier
      exact d (le_antisymm m (e ▸ n))
    have p : (draft A B xs).front i t = 0 :=
      (f.2 (A i) (fun _ b => y _ (b.trans a))).trans (y _ a)
    rw [p,zero_mul]

theorem slab (x : Exact B 1 0 xs) (e : l.block i = l.block j)
    (y : ∀ c, c < i → (A*B) i c = 0) :
    let h := draft A B xs
    (∑ t, Wall.change l h.labels h.front h.back j i t) = (A*B) i j := by
  dsimp only
  simp only [valid_term x e y]
  exact whole x _ _ _


end Sweep

end
end FastLDMI.Blocking.Tree.Tier
