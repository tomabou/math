import FastLDMI.Blocking.Pipe.Scalar.Driving

/-! A surviving row needs only pivot rows in the same slab on the diagonal. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open MM.Schur
namespace Power
variable {N q L M α β : ℕ} {θ : MM.Kernels} {ε σ τ ξ η : ℝ}

open scoped Matrix
namespace Drive
variable {f : Fin k → Fin N} {mask₀ : Flags N} {σ τ u v : Fin N}
    {S P T : Finset (Fin N)} {A D : Table N K} {a b : Fin N → K}
    {H G : Sq K k} {Y : Rect K N k}

def outgoing (f : Fin k → Fin N) (A : Table N K) : Rect K k N :=
  Matrix.of fun j i => A i (f j)

theorem selected_dual (d : MM.Schur.Good s) (h : Selected f S P σ τ)
    (g : Works A S P a b) :
    Dual A S P a b (rise f (panel f A a b σ τ *
      (eliminate s (square f A a b σ τ)).value.1)) :=
  rise_dual h (by rw [Matrix.mul_assoc,selected_inverse d h g,Matrix.mul_one])

theorem valid_term (h : Selected f S P σ τ) (o : Tri A) (b₀ : Best A S T P a b)
    (d : Dual A S P a b (rise f Y)) (r : Live A (rise f Y) S T P u)
    {ℓ : ℕ} (l : Mosaic.Layout n ℓ N) (s : l.block u = l.block v) (t : Fin k) :
    Wall.change l f Y (outgoing f A) v u t = Y u t * A v (f t) := by
  rw [Wall.change,outgoing,Matrix.of_apply]
  split
  · rfl
  rename_i g
  rcases le_or_gt v (f t) with m|m
  · rw [o _ _ m,mul_zero]
  have e : f t ≤ u := by
    by_contra! z
    exact g (le_antisymm (l.earlier m) (s ▸ l.earlier z))
  have a := r.later b₀ d o (f t) (h.mem _) e
  have z : u ≠ f t := fun e => r.unused (e.symm ▸ h.mem _)
  rw [rise_chosen h.injective,if_neg z,zero_add] at a
  rw [a,zero_mul]

theorem diagonal (h : Selected f S P σ τ) (o : Tri A) (b₀ : Best A S T P a b)
    (d : Dual A S P a b (rise f Y)) (r : Live A (rise f Y) S T P u)
    {ℓ : ℕ} (l : Mosaic.Layout n ℓ N) (s : l.block u = l.block v) :
    A v u + ∑ t, Wall.change l f Y (outgoing f A) v u t =
      rise f Y u ⬝ᵥ A v := by
  rw [rise_value]
  simp only [valid_term h o b₀ d r l s]

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
