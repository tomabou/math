import FastLDMI.Blocking.Pipe.Scalar.PaintRow

/-! Each deferred right factor receives the new columns from the same circuit. -/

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

namespace Physical
variable {x : Physical N K} {A : Sq K N} {f : Fin k → Fin N}
    {Y : Sq K k} {mask₀ : Flags N}

open Arms.TF
open scoped Matrix
variable {E : Arms.TF.Engine (Fin N) K} {F : Book (Fin N) K m}
    {w : Fin N → K} {u : Fin N} {ys : List K}

abbrev Stroke (N : ℕ) (K : Type) := RankOne (Fin N) (Fin N) K

def paintFactor (E : Arms.TF.Engine (Fin N) K) (b : ℕ) (p : Stroke N K) :=
  let y := paintRow E b p.2
  Result.mk (p.1,y.value) (fields 2+callWith 3+y.cost+produce 2)

def paintPending (E : Arms.TF.Engine (Fin N) K) (b : ℕ) (xs : List (Stroke N K)) :=
  walk (paintFactor E b) xs

theorem paintPending_time (e : Arms.TF.Good E F c) (b : ℕ) (xs : List (Stroke N K)) :
    (paintPending E b xs).cost ≤ xs.length*((c+110)*(m+1))+5 := by
  have h (p : Stroke N K) (_ : p ∈ xs) :
      (paintFactor E b p).cost ≤ (c+80)*(m+1) := by
    have g := paintRow_time e b p.2
    simp only [paintFactor,add_mul] at g ⊢
    scalar_charges
  refine le_trans (walk_cost _ _ h) ?_
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  simp only [add_mul];omega

theorem paintPending_count (E : Arms.TF.Engine (Fin N) K) (b : ℕ) (xs : List (Stroke N K)) :
    (paintPending E b xs).value.length = xs.length := by
  rw [paintPending,walk_value,List.length_map]

theorem paintPending_cell (e : Arms.TF.Good E F c) (b : ℕ) (xs : List (Stroke N K))
    (i j : Fin N) :
    delta (paintPending E b xs).value i j = delta xs i ⬝ᵥ column F b j := by
  simp only [paintPending,walk_value]
  induction xs with
  | nil => simp [delta,dotProduct]
  | cons p xs ih =>
    have h : delta (p::xs) i = p.1 i • p.2 + delta xs i := by
      funext j;simp [delta]
    rw [h,add_dotProduct,smul_dotProduct,smul_eq_mul,←ih,List.map_cons]
    simp only [delta,List.map_cons,List.sum_cons,paintFactor,paintRow_cell e]

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
