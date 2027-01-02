import NR53.WindowOrdinary
import NR53.RoundsData

/-! Apply the numerical width program to the actual active states of the weighted algorithm. The old state has a physical rectangle at every stage, with an explicit initialization on the first stage. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rounds
open Finset Phase Forest Launch Substitute.Pool Packing
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {x : Launch.Task F} {c : Fin x.1.pairs → ℤ}
  {k : ℕ} {δ : ℝ} {d : Reader F}
variable {s : State F}
variable {j : ℕ} {u : ℕ} {v : Grid F}
  {A : I → Launch.Task F} {S : I → State F} {B : I → ℕ} {V : I → Grid F}
  {C : ∀ i, Fin (A i).1.pairs → ℤ}

def current (x : Launch.Task F) (s : State F) := (job x s).1.1.1

theorem Invariant.valid (q : Invariant x c s) : Window.Valid (current x s) :=
  ⟨_,_,_,_,_,_,_,q.full.ready,single x s⟩

theorem initial_blank (x : Launch.Task F) : Window.blank (current x (init x)).2 := rfl

end NR53.Branched.Rounds
