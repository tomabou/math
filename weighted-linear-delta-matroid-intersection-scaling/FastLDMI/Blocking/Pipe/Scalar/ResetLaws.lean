import FastLDMI.Blocking.Pipe.Scalar.OpenPage

/-! Only newly announced columns need fresh upper bounds. Older columns keep their paid cursors across changes of the numerical screen. -/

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

def reload (l : Layout n ℓ N) (steps : ℕ) (H : Finset (Fin N)) (b : Pages n ℓ) :
    Pages n ℓ := fun j => reset l steps H j (b j)

variable {w' : Screen n ℓ N I X K} {P' S' R' : Finset (Fin N)}

structure Change (w : Screen n ℓ N V W K) (P S R : Finset (Fin N))
    (w' : Screen n ℓ N I X K) (P' S' R' H : Finset (Fin N)) : Prop where
  steps : w.steps = w'.steps
  width : w.table.width = w'.table.width
  preserved : ∀ j ∈ P' \ S', j ∉ H → j ∈ P \ S ∧
    Backward w.table.value w'.table.value R R' j

theorem Change.restore (c : Change w P S R w' P' S' R' H) (e : w.Exact P S R z₀)
    (d : w.Good P S R) (y : w'.Good P' S' R') (h : w'.Price t δ r) :
    w'.Cover P' S' R' (reload w'.layout w'.steps H z₀) := by
  intro v
  have b := e v
  refine ⟨reset_ok (c.steps ▸ b.1),?_⟩
  intro j m
  by_cases l : w'.layout.site v j ∈ H
  · exact open_col h y m (by simp [reload,reset,l]) (by simp [reload,reset,l])
  obtain ⟨a,q⟩ := c.preserved _ m l
  have z := (b.2 j a).toCeiling.transfer d.paths a q
  rw [c.width] at z
  constructor
  · simpa only [reload,reset,if_neg l] using z.inside
  simpa only [reload,reset,if_neg l] using z.outside

end Screen

end Mosaic

end Numeric

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar
