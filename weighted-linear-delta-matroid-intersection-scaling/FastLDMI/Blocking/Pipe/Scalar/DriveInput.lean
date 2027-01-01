import FastLDMI.Blocking.Pipe.Scalar.DriveLane

/-! Read the selected pivot columns and pivot rows from delayed physical storage, applying visibility tests. -/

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

structure Input (N : ℕ) (V W K : Type) where
  table : Buffer V W K
  lens : Aperture N V W
  first : Fin N
  second : Fin N
  left : Query W
  right : Query W

namespace Input
variable (x : Input N V W K)
def raw := matrix x.table x.lens
def start (i : Fin N) := Numeric.cell x.table (x.lens.rows i) x.left
def finish (i : Fin N) := Numeric.cell x.table (x.lens.rows i) x.right
def need (j : Fin N) :=
  if j=x.first then x.left else if j=x.second then x.right else x.lens.cols j

def access (c : Query W) (i : Fin N) :=
  let r := x.lens.rows i
  let y := x.table.probe r.site c.site
  Result.mk (if opens r c then y.value else 0)
    (fields 2+fields 3+3*fetch1+callWith 3+y.cost+3*test1+pass1+produce 1)

theorem access_eq (c : Query W) (i : Fin N) :
    x.access c i = ⟨Numeric.cell x.table (x.lens.rows i) c,
      22+accessCost x.table.pending.length⟩ := by
  simp only [access,probe,Result.mk.injEq]
  exact ⟨rfl,by scalar_charges⟩

def incoming (j i : Fin N) :=
  let y := x.access (x.need j) i
  Result.mk y.value (fields 5+2*test1+2*fetch1+callWith 3+y.cost+produce 1)

theorem incoming_eq (j i : Fin N) :
    x.incoming j i =
      ⟨target x.raw x.start x.finish x.first x.second j i,
        41+accessCost x.table.pending.length⟩ := by
  simp only [incoming,access_eq,Result.mk.injEq]
  refine ⟨?_,by scalar_charges⟩
  simp only [target,need]
  split <;> first | rfl | split <;> rfl
end Input

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
