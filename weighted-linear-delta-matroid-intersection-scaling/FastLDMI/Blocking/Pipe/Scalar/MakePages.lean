import FastLDMI.Blocking.Pipe.Scalar.ResetLaws

/-! Blank and updated pages are materialized by two single-index writes per column. Their outer arrays store the handles. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag Spool
open MM (Result Bound tabulate Mat)
open Control
noncomputable section

namespace Numeric
variable {I X Y V W D K : Type} [Field K] [DecidableEq K] 
    {a b c i j k n t m r ε δ G C : ℕ}
    {g : Curve.Shape} {x : Curve.Schedule} {s : MM.Seed} {d : Curve.Sizes}

open Activation Pointer
namespace Mosaic
variable {N ℓ steps group width height : ℕ}
  {i' j' : Fin N} {row col : Fin n} {lane : Fin ℓ}
  {P R S T H Z : Finset (Fin N)}
  {M : Table N K} {p q χ : CursorMap n}

variable {l : Layout n ℓ N} {D : Finset (Fin ℓ)}

variable {k₀ k₁ : Keys n} {w : Screen n ℓ N V W K}

namespace Screen

variable {x₀ : Pulse n}

variable {Y₀ Y₁ : State n ℓ N} {z₀ z₁ : Pages n ℓ}

def blankPage (n steps : ℕ) : Result (Keys n) :=
  let t := tabulate (Bound.given n) (fun i => Result.mk i.val pass1)
  let y := alloc n steps
  ⟨⟨t.value,y.value⟩,callWith 1+t.cost+callWith 2+y.cost+produce 2⟩

theorem blankPage_eq (n steps : ℕ) : blankPage n steps = ⟨blank n steps,19+n*8⟩ := by
  unfold blankPage
  rw [MM.tabulate_uniform (Bound.given n) Fin.val]
  simp only [alloc_eq,blank,Result.mk.injEq,MM.loopCost,true_and]
  scalar_charges

def emptyPages (n ℓ steps : ℕ) :=
  tabulate (Bound.given ℓ) (fun _ => blankPage n steps)

theorem emptyPages_eq (n ℓ steps : ℕ) :
    emptyPages n ℓ steps = ⟨fun _ => blank n steps,3+ℓ*(19+n*8+3)⟩ := by
  unfold emptyPages
  simp only [blankPage_eq]
  exact MM.tabulate_uniform _ _ _

def newPage (l : Layout n ℓ N) (steps : ℕ) (H : Finset (Fin N))
    (j : Fin ℓ) (b : Keys n) : Result (Keys n) :=
  let charge := 2*arith1+2*fetch1+test1+pass1
  let a := tabulate (Bound.given n)
    (fun i => Result.mk (if l.site j i ∈ H then i.val else b.here i) charge)
  let t := tabulate (Bound.given n)
    (fun i => Result.mk (if l.site j i ∈ H then steps else b.far i) charge)
  ⟨⟨a.value,t.value⟩,fields 2+2*callWith 4+a.cost+t.cost+produce 2⟩

theorem newPage_eq (l : Layout n ℓ N) (H : Finset (Fin N)) (j : Fin ℓ) (b : Keys n) :
    newPage l steps H j b = ⟨reset l steps H j b,31+n*18⟩ := by
  simp only [newPage]
  rw [MM.tabulate_uniform (Bound.given n) (fun i => if l.site j i ∈ H then i.val else b.here i),
    MM.tabulate_uniform (Bound.given n) (fun i => if l.site j i ∈ H then steps else b.far i)]
  simp only [reset,Result.mk.injEq,MM.loopCost,true_and]
  scalar_charges

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
