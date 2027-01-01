import FastLDMI.Blocking.Pipe.Tree.NeedleConstrain

/-! Read the square constraint matrix on the compact indices and multiply the answer by the stored physical columns. -/

namespace FastLDMI.Blocking.Tree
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

namespace Needle
variable {f : Fin k → Fin N} {Y Z : Sq K k} {a₀ b₀ : Fin k → K} {p₀ : Fin N → K}

def load (A : Sq K N) (f : Fin k → Fin N) (p : Fin N → K) :=
  let r := tabulate (Bound.given k) fun i =>
    tabulate (Bound.given k) fun j =>
      Result.mk (A (f i) (f j) + p (f i)*p (f j)) (6*fetch1+2*arith1)
  Result.mk (Matrix.of r.value) (callWith 3+r.cost+produce 1)

theorem load_eq (A : Sq K N) (f : Fin k → Fin N) (p : Fin N → K) :
    load A f p = ⟨test A f p,13 + 6*k + 11*k*k⟩ := by
  simp only [load,MM.tabulate_uniform,MM.loopCost,Result.mk.injEq]
  constructor
  · rfl
  ring_nf
  scalar_charges

def read (A : Sq K N) (f : Fin k → Fin N) (b : Fin k → K) (i : Fin N) :
    List (Fin k) → Result K
  | [] => ⟨0,readNode 0+produce 1⟩
  | j :: js =>
    let y := read A f b i js
    ⟨A i (f j) * b j + y.value,readNode 2+callWith 5+y.cost+4*fetch1+2*arith1+produce 1⟩

theorem read_eq (A : Sq K N) (f : Fin k → Fin N) (b : Fin k → K) (i : Fin N)
    (l : List (Fin k)) :
    read A f b i l =
      ⟨(l.map fun j => A i (f j) * b j).sum,4 + l.length*23⟩ := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [read,ih,List.length_cons,List.map_cons,List.sum_cons,Result.mk.injEq,true_and]
    scalar_charges

end Needle

end
end FastLDMI.Blocking.Tree
