import FastLDMI.Blocking.Pipe.Scalar.EraseRight

/-! Install an already fetched column using its array handle and retire earlier contributions. -/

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

def post (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (u : Fin N) (w : Fin N → K) :
    Result (Data ℓ N K) :=
  let k := l.block u
  let y := wipe u (x.pending k)
  ⟨⟨Function.update x.base u w,Function.update x.pending k y.value⟩,
    fields 2+arith1+fetch1+callWith 2+y.cost+2*store1+produce 2⟩

theorem post_size (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (u : Fin N)
    (w : Fin N → K) (j : Fin ℓ) :
    ((post l x u w).value.pending j).length = (x.pending j).length := by
  by_cases d : j = l.block u
  · subst j;simp [post,wipe_length]
  simp [post,d]

theorem post_cell (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K)
    (u : Fin N) (w : Fin N → K) (j i : Fin N) :
    cell l (post l x u w).value j i = if j=u then w i else cell l x j i := by
  by_cases d : j=u
  · subst j;simp [post,cell,wipe_delta]
  by_cases y : l.block j = l.block u <;> simp [post,cell,wipe_delta,y,d]

theorem post_time (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K)
    (u : Fin N) (w : Fin N → K) (h : height x z) :
    (post l x u w).cost ≤ 36*z+30 := by
  have := wipe_time u (x.pending (l.block u))
  have y := h (l.block u)
  simp only [post];scalar_charges

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
