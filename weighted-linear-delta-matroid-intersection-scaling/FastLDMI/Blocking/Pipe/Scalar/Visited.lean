import FastLDMI.Blocking.Pipe.Scalar.AppendMask

/-! The invariant records exactly the live prefix, resolved pages already visited and valid ceilings on all untouched pages. -/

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

structure Visited (w : Screen n ℓ N V W K) (P S R : Finset (Fin N)) (D : Finset (Fin ℓ))
    (x : State n ℓ N) : Prop where
  mask : w.layout.Accepted x.live R D
  early : ∀ j ∈ D, w.Resolved P S R j (x.page j)
  late : ∀ j ∉ D, w.Ready P S R j (x.page j)

theorem Visited.next (e : w.Visited P S R D Y₀)
    (g : w.Price t δ r) (d : w.Good P S R) (a : ∀ i, i ∈ D ↔ i < lane) :
    w.Visited P S R (insert lane D) (w.visit P S lane Y₀).value := by
  have h := w.layout.before e.mask a
  have z : lane ∉ D := fun u => lt_irrefl _ ((a _).mp u)
  obtain ⟨v,y⟩ := enter_ok h g (e.late _ z) d
  simp only [visit,append_eq,v]
  constructor
  · exact w.layout.accept e.mask _
  · intro j u
    by_cases r : j = lane
    · subst j;simp only [Function.update_self];exact y
    simp only [Function.update_of_ne r]
    exact e.early _ ((mem_insert.mp u).resolve_left r)
  intro j u
  have v := not_or.mp (mt mem_insert.mpr u)
  simp only [Function.update_of_ne v.1]
  exact e.late _ v.2

def total (t steps : ℕ) (b : Pages n ℓ) := ∑ j, charge t steps (b j)

theorem change_page (j : Fin ℓ) (b : Keys n) :
    total t steps (Function.update z₀ j b) + charge t steps (z₀ j) =
    total t steps z₀ + charge t steps b := by
  have e : (fun i => charge t steps (Function.update z₀ j b i)) =
      Function.update (fun i => charge t steps (z₀ i)) j (charge t steps b) := by
    funext i;by_cases h : i = j
    · subst i;rw [Function.update_self,Function.update_self]
    rw [Function.update_of_ne h,Function.update_of_ne h]
  simp only [total,e]
  exact vol_change _ _ _

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
