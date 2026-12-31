import NR53.WindowReader
import NR53.RestitchResumed
import NR53.ArchiveFee

/-! The new outer iteration. Each successful call includes both an empty and a genuine exchange. The full state is a mathematical witness for its projection. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds.Sweep
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F}
variable {j : ℕ} {u : ℕ} {v : Grid F}
  {A : I → Launch.Task F} {S : I → State F} {B : I → ℕ} {V : I → Grid F}
  {C : ∀ i, Fin (A i).1.pairs → ℤ}
variable {b : ℕ} {Z : I → State F × Phys.Uncut.RankedGrid F} {z : State F × Phys.Uncut.RankedGrid F} {T : I → ℝ}

abbrev Data (F : Type) := State F × Phys.Uncut.RankedGrid F

def first (x : Launch.Task F) : Data F :=
  (init x,Window.initial (current x (init x)).2,Window.natural (current x (init x)).2)

def ordered (z : Data F) := ∀ t, Window.Preferred z.1.2.2.1.1 z.2.2 t

structure Correct (x : Launch.Task F) (c : Fin x.1.pairs → ℤ) (z : Data F) : Prop where
  invariant : Invariant x c z.1
  sums : Summed z.1.2.2.1.1
  stored : Window.Stored z.1.2.2.1.1 z.2.1
  ranks : ordered z

theorem entry (h : Starts x c) : Correct x c (first x) := by
  have a := initial h
  exact ⟨a,fun _ _ => Front.Pile.Sums.empty rfl,
    (initial_blank x).starting a.valid a.ordered,(initial_blank x).order⟩

end NR53.Branched.Rounds.Sweep
