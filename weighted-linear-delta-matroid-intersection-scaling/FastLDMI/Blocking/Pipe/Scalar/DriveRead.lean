import FastLDMI.Blocking.Pipe.Scalar.DriveInput

/-! Scalar evaluation of the three matrices needed for the compact row operation. -/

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

namespace Input
variable {x : Input N V W K}

def squareRead (x : Input N V W K) (f : Fin k → Fin N) :=
  tabulate (Bound.given k) fun i => tabulate (Bound.given k) fun j =>
    let y := x.incoming (f j) (f i)
    Result.mk y.value (2*fetch1+callWith 3+y.cost+produce 1)

def panelRead (x : Input N V W K) (f : Fin k → Fin N) :=
  tabulate (Bound.given N) fun i => tabulate (Bound.given k) fun j =>
    let y := x.incoming (f j) i
    Result.mk (gain K x.first x.second i (f j) - y.value)
      (3*fetch1+callWith 3+y.cost+3*test1+pass1+arith1+produce 1)

def rowsRead (x : Input N V W K) (f : Fin k → Fin N) :=
  tabulate (Bound.given k) fun i => tabulate (Bound.given N) fun j =>
    let y := x.access (x.lens.cols j) (f i)
    Result.mk y.value (4*fetch1+callWith 3+y.cost+produce 1)

def parts (x : Input N V W K) (f : Fin k → Fin N) : Result (MM.Schur.Parts K N k) :=
  let a := x.squareRead f
  let b := x.panelRead f
  let c := x.rowsRead f
  ⟨(Matrix.of a.value,Matrix.of b.value,Matrix.of c.value),
    3*callWith 2+a.cost+b.cost+c.cost+produce 3⟩

def price (N k t : ℕ) := 3*callWith 2+
  MM.loopCost k (MM.loopCost k (53+accessCost t)) +
  MM.loopCost N (MM.loopCost k (59+accessCost t)) +
  MM.loopCost k (MM.loopCost N (36+accessCost t)) + produce 3

theorem parts_eq (x : Input N V W K) (f : Fin k → Fin N) :
    x.parts f = ⟨(square f x.raw x.start x.finish x.first x.second,
      panel f x.raw x.start x.finish x.first x.second,outgoing f x.raw),
      price N k x.table.pending.length⟩ := by
  simp only [parts,squareRead,panelRead,rowsRead,incoming_eq,access_eq,MM.tabulate_uniform,
    Result.mk.injEq]
  refine ⟨rfl,?_⟩
  simp only [price,callWith,fields,sendArgs,fetch1,pass1,store1,returnArgs,produce,
    arith1,test1,MM.loopCost]
  ring

end Input

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
