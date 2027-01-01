import FastLDMI.Blocking.Pipe.Scalar.EnterReady

/-! Append the current accepted mask to the processed prefix. Every bit of the enlarged mask is written explicitly. -/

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

def joinBits (F H : Finset (Fin N)) :=
  bits (.emit (.disj (.read F) (.read H)))

theorem joinBits_eq (F H : Finset (Fin N)) : joinBits F H = ⟨F ∪ H,3+N*7⟩ := by
  unfold joinBits
  rw [bits_sweep]
  refine congrArg (fun s => Result.mk s (3+N*7)) ?_
  ext;simp [BitScript.run]

def append (w : Screen n ℓ N V W K) (v : Fin ℓ) (Z : Finset (Fin N)) (F : Finset (Fin n)) :=
  let u := (w.inquiry v Z).jobs F
  let y := joinBits Z u.value
  Result.mk y.value (arith1+callWith 2+u.cost+callWith 2+y.cost+produce 1)

theorem append_eq (w : Screen n ℓ N V W K) (v : Fin ℓ) (Z : Finset (Fin N))
    (F : Finset (Fin n)) : w.append v Z F = ⟨w.layout.collect v Z F,20+N*16⟩ := by
  simp only [append,Inquiry.jobs_eq,joinBits_eq,slot_eq,Layout.collect,Result.mk.injEq,true_and]
  scalar_charges

abbrev Pages (n ℓ : ℕ) := Fin ℓ → Keys n

structure State (n ℓ N : ℕ) where
  live : Finset (Fin N)
  page : Pages n ℓ

def visit (w : Screen n ℓ N V W K) (P S : Finset (Fin N))
    (v : Fin ℓ) (x : State n ℓ N) : Result (State n ℓ N) :=
  let b := w.enter v P S x.live (x.page v)
  let z := w.append v x.live b.value.live
  ⟨⟨z.value,Function.update x.page v (keys b.value)⟩,
    fields 2+fetch1+callWith 6+b.cost+fields 4+callWith 4+z.cost+
    produce 2+store1+produce 2⟩

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
