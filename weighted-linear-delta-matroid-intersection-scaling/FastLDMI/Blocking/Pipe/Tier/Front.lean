import FastLDMI.Blocking.Pipe.Tier.Elders

/-! Isolating a fixed number of recent rank-one updates in each local block. -/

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

def head (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ) (i j : Fin N) :=
  delta ((x.pending (l.block j)).take h) i j

def bottom (x : Data ℓ N K) (h : ℕ) : Wall.Data ℓ N K :=
  ⟨x.base,fun p => (x.pending p).drop h⟩

theorem split (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (h : ℕ) (i j : Fin N) :
    Wall.cell l (bottom x h) j i + head l x h i j = Wall.cell l x j i := by
  have e := congrArg (fun t => delta t i j) (List.take_append_drop h (x.pending (l.block j)))
  simp only [delta,List.map_append,List.sum_append] at e
  simp only [head,Wall.cell,bottom,delta]
  rw [← e]
  abel

def lift (x : Data ℓ N K) (ys : List (Stroke N K)) : Data ℓ N K :=
  ⟨x.base,fun p => ys ++ x.pending p⟩

@[simp] theorem lifted_bot (x : Data ℓ N K) (ys : List (Stroke N K)) (h : ℕ) :
    bottom (lift x ys) (ys.length+h) = bottom x h := by
  simp [bottom,lift,List.drop_length_add_append]

theorem lifted (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (ys : List (Stroke N K)) (h : ℕ)
    (i j : Fin N) :
    head l (lift x ys) (ys.length+h) i j = head l x h i j + delta ys i j := by
  simp only [head,lift,List.take_length_add_append,delta,List.map_append,List.sum_append];abel

theorem lift_cell (l : Mosaic.Layout n ℓ N) (x : Data ℓ N K) (ys : List (Stroke N K)) (i j : Fin N) :
    Wall.cell l (lift x ys) j i = Wall.cell l x j i + delta ys i j := by
  simp only [Wall.cell,lift,delta,List.map_append,List.sum_append];abel


end Front

end
end FastLDMI.Blocking.Tree.Tier
