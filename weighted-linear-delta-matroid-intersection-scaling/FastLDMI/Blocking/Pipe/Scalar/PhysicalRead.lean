import FastLDMI.Blocking.Pipe.Scalar.PhysicalTable

/-! Sequentially probe the principal block, its selected columns and its selected rows. Candidate coefficients are needed even on the selected rows. -/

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

def getCore (x : Physical N K) (f : Fin k → Fin N) :=
  tabulate (Bound.given k) (fun i => tabulate (Bound.given k) (fun j =>
    let g := x.table.probe (f i) (f j)
    Result.mk g.value (3*fetch1+callWith 3+g.cost+produce 1)))

def getLeft (x : Physical N K) (f : Fin k → Fin N) :=
  tabulate (Bound.given N) (fun i => tabulate (Bound.given k) (fun j =>
    let g := x.table.probe i (f j)
    Result.mk (g.value + if i = f j then 1 else 0)
      (2*fetch1+callWith 3+g.cost+test1+pass1+arith1+produce 1)))

def getRight (x : Physical N K) (f : Fin k → Fin N) :=
  tabulate (Bound.given k) (fun i => tabulate (Bound.given N) (fun j =>
    let g := x.table.probe (f i) j
    Result.mk (x.coeff (f i) j - g.value)
      (5*fetch1+callWith 3+g.cost+arith1+produce 1)))

def fetchParts (x : Physical N K) (f : Fin k → Fin N) : Result (MM.Schur.Parts K N k) :=
  let a := x.getCore f
  let b := x.getLeft f
  let c := x.getRight f
  ⟨(Matrix.of a.value, Matrix.of b.value, Matrix.of c.value),
    3*callWith 2+a.cost+b.cost+c.cost+produce 3⟩

def price (N k h : ℕ) :=
  3*callWith 2 + MM.loopCost k (MM.loopCost k (13+accessCost h)) +
    MM.loopCost N (MM.loopCost k (15+accessCost h)) +
    MM.loopCost k (MM.loopCost N (16+accessCost h)) + produce 3

theorem fetchParts_eq (x : Physical N K) (f : Fin k → Fin N) :
    x.fetchParts f = ⟨(x.coreAt f,x.leftAt f,x.rightAt f),price N k x.table.pending.length⟩ := by
  simp only [fetchParts,getCore,getLeft,getRight,probe,MM.tabulate_uniform]
  rw [Result.mk.injEq]
  refine ⟨rfl,?_⟩
  simp only [price,MM.loopCost,fetch1,callWith,fields,sendArgs,pass1,produce,
    returnArgs,store1,arith1,test1]
  ring

end Physical

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
