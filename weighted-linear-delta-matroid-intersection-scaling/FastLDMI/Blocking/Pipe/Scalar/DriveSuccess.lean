import FastLDMI.Blocking.Pipe.Scalar.DriveForward

/-! Compact pivot selection through the charged update of every diagonal slab. -/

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

variable {ℓ z : ℕ} {l : Mosaic.Layout n ℓ N} {w : Wall.Data ℓ N K}

def turn (θ : MM.Kernels) (l : Mosaic.Layout n ℓ N) (z : ℕ)
    (x : Input N V W K) (w : Wall.Data ℓ N K) (m : Flags N) :=
  let p := compact m
  let r := motion θ.wide x p.value.index
  let y := Wall.amend l θ z w p.value.index r.value.1 r.value.2
  Result.mk y.value (callWith 1+p.cost+fields 2+fetch1+callWith 3+r.cost+
    fields 2+callWith 7+y.cost+produce 1)

theorem selection (h : MM.Schur.mask mask₀ ∩ S = {x.first,x.second})
    (e : x.first ≠ x.second) :
    Selected (compact mask₀).value.index S (MM.Schur.mask mask₀) x.first x.second :=
  ⟨(compact_chosen _).injective,(compact_chosen _).range,h,e⟩

theorem turn_ok (g : Permit θ N q C) (y : n*n ≤ L + N*q*z) (m : Wall.height w n)
    (h : MM.Schur.mask mask₀ ∩ S = {x.first,x.second}) (e : x.first ≠ x.second)
    (t : Tri x.raw) (b₀ : Best x.raw S T (MM.Schur.mask mask₀) x.start x.finish)
    (l : Mosaic.Layout n ℓ N) :
    Wall.height (turn θ l z x w mask₀).value z ∧
      ∃ D, Dual x.raw S (MM.Schur.mask mask₀) x.start x.finish D ∧
        ∀ u, Live x.raw D S T (MM.Schur.mask mask₀) u →
        ∀ v, l.block u = l.block v → Wall.cell l w v u = x.raw v u →
          Wall.cell l (turn θ l z x w mask₀).value v u = D u ⬝ᵥ x.raw v := by
  have a := selection h e
  have d := selected_dual g.square a b₀.2.1
  obtain ⟨p,r⟩ := Wall.amend_ok g l a.injective m y
    (coefficients θ.wide x (compact mask₀).value.index)
    (outgoing (compact mask₀).value.index x.raw)
  simp only [turn,motion_value g.square a.positive]
  refine ⟨p,_,d,fun u c v o z => ?_⟩
  rw [r v u o.symm,z]
  exact diagonal a t b₀ d c l o

end Input

end Drive

end Power

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
