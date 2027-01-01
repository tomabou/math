import FastLDMI.Blocking.Pipe.Scalar.Inactive

/-! Construct the derived local arrays explicitly. Prefixes are bit arrays, so installing one as a survey mask copies only its handle. -/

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

def axis (l : Layout n ℓ N) (v : Fin ℓ) :=
  tabulate (Bound.given n) (fun i => Result.mk (l.site v i) (2*arith1+fetch1))

theorem axis_eq (l : Layout n ℓ N) (v : Fin ℓ) :
    axis l v = ⟨l.site v,3+n*6⟩ := MM.tabulate_uniform _ _ _

def restrictTo (l : Layout n ℓ N) (j : Fin ℓ) (P : Finset (Fin N)) :=
  bits (.portion (n := n) j.val (l.end_le j) P)

theorem restrictTo_eq (l : Layout n ℓ N) (j : Fin ℓ) (P : Finset (Fin N)) :
    restrictTo l j P = ⟨l.portion j P,3+n*7⟩ := by
  unfold restrictTo
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+n*7)) ?_
  ext;simp [BitScript.run,Layout.portion,Layout.site,Layout.offset]

def enter (w : Screen n ℓ N V W K) (v : Fin ℓ) (P S Z : Finset (Fin N))
    (b : Keys n) : Result (Pulse n) :=
  let y := axis w.layout v
  let d := restrictTo w.layout v P
  let t := restrictTo w.layout v S
  let a := Activation.Readout.mk y.value w.data
  let r := w.inquiry v Z
  let z := r.recheck a d.value t.value b.here b.far
  ⟨z.value,fields 4+fields 7+fields 2+callWith 2+y.cost+2*callWith 3+d.cost+t.cost+
    produce 2+arith1+produce 7+produce 3+callWith 6+z.cost+produce 1⟩

theorem enter_eq (w : Screen n ℓ N V W K) (v : Fin ℓ) (P S Z : Finset (Fin N))
    (b : Keys n) :
    let z := (w.inquiry v Z).recheck (w.slab v) (w.layout.portion v P)
      (w.layout.portion v S) b.here b.far
    w.enter v P S Z b = ⟨z.value,85+n*20+z.cost⟩ := by
  simp only [enter,axis_eq,restrictTo_eq,slab,Result.mk.injEq,true_and]
  scalar_charges

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
