import FastLDMI.Blocking.Pipe.Tier.Realize

/-! Packaging a variable-width physical prefix into row and column arrays. -/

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



namespace Shadow
open Mosaic Wall
open Physical (Stroke)
variable {l : Mosaic.Layout n ℓ N} {j' j'' : Fin ℓ} {p : ℕ} {x : Wall.Data ℓ N K}
    {f : Fin k → Fin N} {sheet : Sheet N} {pkt : Physical.Packet K N}

variable {u₀ : Physical N K} {i₀ i₁ : Fin N}
    {tail : Wall.Data ℓ N K} {xs ys zs : List (Physical.Stroke N K)}
    {ix : List (Fin N)}

open Front Rewind
variable {i j : Fin N} {v₀ : Fin N → K}

def project (θ : MM.Kernels) (l : Mosaic.Layout n ℓ N) (z : ℕ)
    (x : Data ℓ N K) (sheet : Sheet N) (R S : Finset (Fin N)) (a : ℕ)
    (xs : List (Stroke N K)) :=
  let p := Numeric.pack xs
  let y := tabulate (Bound.given N) fun i => tabulate (Bound.given xs.length) fun k =>
    Result.mk (if i ∈ R ∧ i.val < a then (p.value k).1 (sheet i).row.site else 0)
      (7*fetch1+2*test1+pass1)
  let w := tabulate (Bound.given xs.length) fun k => tabulate (Bound.given N) fun j =>
    Result.mk (if (j ∈ R ∧ j ∉ S) ∧ j.val < a then (p.value k).2 (sheet j).col.site else 0)
      (8*fetch1+3*test1+pass1)
  let v := Sweep.revise θ l z x (Matrix.of y.value) (Matrix.of w.value)
  Result.mk v.value (callWith 1+p.cost+fields 2+2*callWith 3+y.cost+w.cost+
    callWith 6+v.cost+produce 1)

theorem projected (v : Permit θ N q C) (b : 0 < xs.length) (h : xs.length ≤ N)
    (d : Wall.height x n) (l : Mosaic.Layout n ℓ N) (sheet : Sheet N)
    (R S : Finset (Fin N)) (a z : ℕ) :
    Wall.height (project θ l z x sheet R S a xs).value z ∧
    ∀ j i, l.block i = l.block j → (∀ c, c < i → amount sheet R S a xs i c = 0) →
      Wall.cell l (project θ l z x sheet R S a xs).value j i =
        Wall.cell l x j i + amount sheet R S a xs i j := by
  simp only [project,Numeric.pack_value,MM.tabulate_uniform]
  exact Sweep.revised v b h d (Nat.le_add_right _ _) l (left sheet R a xs) (right sheet R S a xs)


end Shadow

end
end FastLDMI.Blocking.Tree.Tier
