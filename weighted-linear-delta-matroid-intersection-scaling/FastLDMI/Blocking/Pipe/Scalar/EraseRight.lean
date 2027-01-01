import FastLDMI.Blocking.Pipe.Scalar.Wall

/-! Zeroing the older contributions at an added column. -/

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

open Mosaic
open Physical (Stroke)
namespace Wall
variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {u v : Fin N} {i₀ i₁ : Fin n}
  {w : Fin N → K} {xs : List (Physical.Stroke N K)}
variable {x : Data ℓ N K}

def strike (u : Fin N) (p : Physical.Stroke N K) :=
  Result.mk (p.1,Function.update p.2 u 0) (fields 2+pass1+store1+produce 2)

def wipe (u : Fin N) (xs : List (Physical.Stroke N K)) :=
  walk (strike u) xs

theorem wipe_time (u : Fin N) (xs : List (Physical.Stroke N K)) :
    (wipe u xs).cost ≤ xs.length*36+5 := by
  apply le_trans (walk_cost (n:=11) _ _ (fun i _ => by simp only [strike];scalar_charges))
  omega

theorem wipe_length (u : Fin N) (xs : List (Physical.Stroke N K)) :
    (wipe u xs).value.length = xs.length := by rw [wipe,walk_value,List.length_map]

theorem wipe_delta (u : Fin N) (xs : List (Physical.Stroke N K)) (i j : Fin N) :
    delta (wipe u xs).value i j = if j = u then 0 else delta xs i j := by
  simp only [wipe,walk_value]
  induction xs with
  | nil => simp [delta]
  | cons p xs ih =>
    by_cases d : j = u
    · subst j
      simpa [delta,strike] using ih
    · simpa [delta,strike,d] using ih

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
