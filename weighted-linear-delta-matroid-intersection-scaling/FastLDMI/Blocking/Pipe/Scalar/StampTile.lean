import FastLDMI.Blocking.Pipe.Scalar.Stamp

/-! Scatter a compact product into the diagonal block addressed by the lane. -/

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

def patchRow (l : Mosaic.Layout n ℓ N) (ids : List (Fin N)) (V : Table n K) (U : Table N K)
    (j : Fin N) :=
  let y := Setup.fill (fun i =>
    Result.mk (V (l.index i) (l.index j)) (2*arith1+2*fetch1+produce 1)) (U j) ids
  Result.mk y.value (fetch1+callWith 3+y.cost+produce 1)

def stamp (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (V : Table n K) (U : Table N K) :=
  let z := portion l p
  let r := Setup.fill (patchRow l z.value V U) U z.value
  Result.mk r.value (callWith 2+z.cost+callWith 3+r.cost+produce 1)

theorem stamp_cell (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (V : Table n K) (U : Table N K)
    (j i : Fin N) :
    (stamp l p V U).value j i =
      if l.block j = p ∧ l.block i = p then V (l.index i) (l.index j) else U j i := by
  simp only [stamp,fill_sparse,portion_has,patchRow]
  by_cases h : l.block j = p <;> simp [h,fill_sparse,portion_has]

theorem stamp_time (l : Mosaic.Layout n ℓ N) (p : Fin ℓ) (V : Table n K) (U : Table N K) :
    (stamp l p V U).cost ≤ 220*(n*n) := by
  have a : (portion l p).value.length = n := by
    rw [portion_eq,List.length_map,List.length_finRange]
  have b (j : Fin N) : (patchRow l (portion l p).value V U j).cost ≤ 37*n+20 := by
    have y := fill_time (t:=7) (fun i =>
      Result.mk (V (l.index i) (l.index j)) (2*arith1+2*fetch1+produce 1)) (U j)
      (portion l p).value (fun _ => le_rfl)
    rw [a] at y
    simp only [fields,produce,arith1,fetch1,pass1,returnArgs,store1] at y
    simp only [patchRow]
    scalar_charges
  have c := fill_time _ U (portion l p).value b
  rw [a] at c
  have d := portion_time l p
  have e := Nat.le_mul_of_pos_left n l.positive
  have y := l.positive
  simp only [stamp,callWith,fields,fetch1,produce,store1,sendArgs,returnArgs,pass1]
  ring_nf at c d e ⊢
  omega

end Wall

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
