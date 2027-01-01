import FastLDMI.Blocking.Pipe.Scalar.Ground

/-! Stored local pages on a common index set. Only cells belonging to one slab are read. -/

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

structure Data (ℓ N : ℕ) (K : Type) where
  base : Fin N → Fin N → K
  pending : Fin ℓ → List (Physical.Stroke N K)

variable {x : Data ℓ N K}

def cell (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (j i : Fin N) :=
  x.base j i + delta (x.pending (l.block j)) i j

def expose (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) : Result (LocalData (Fin N) K) :=
  let p := tabulate (Bound.given N) (fun i =>
    Result.mk (x.pending (l.block i)) (fetch1+arith1+fetch1))
  ⟨⟨x.base,p.value⟩,fields 2+callWith 2+p.cost+produce 2⟩

def height (x : Data ℓ N K) (z : ℕ) := ∀ lane, (x.pending lane).length ≤ z

def mass (x : Data ℓ N K) := ∑ lane, (x.pending lane).length

theorem expose_height (h : height x z) (l : Mosaic.Layout n ℓ N) (j : Fin N) :
    ((expose l x).value.terms j).length ≤ z := by
  simp only [expose,MM.tabulate_uniform]
  exact h _

theorem expose_cell (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (j i : Fin N) :
    (expose l x).value.base j i +
      (((expose l x).value.terms j).map (fun p => p.1 i * p.2 j)).sum = cell l x j i := by
  simp only [expose,MM.tabulate_uniform];rfl

theorem expose_time (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) :
    (expose l x).cost ≤ 8*N+22 := by
  simp only [expose,MM.tabulate_uniform,MM.loopCost]
  scalar_charges

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
