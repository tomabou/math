import NR53.SparseCardRebase
import NR53.ViewRun
import NR53.VisitBudget
import NR53.TraceGridDevice

/-! A semantic invariant for the retained rank and parent arrays. The charge for a full visit is taken from the action actually applied to these arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Reserve Alarm
variable {F X Y Z : Type} [Field F] [DecidableEq F] {n m i j : ℕ}
open Skew Skew.Hubs Wedge
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) {ρ : Fin n → ℕ} {z : Carried F} {base : Mem ℕ}
  {ds : List Alarm.Record} {d : Alarm.Record}
open Stages Phys Phys.Bands Activity Pilot
open Scope
variable {r : ℕ} {v : Held.Frame F}
variable {v' : Held.Frame F} {s : Pocket F} {i₀ k t : ℕ} {e : Engine F}
variable {a : Film F}
variable {c : Device F} {s' : Pocket F} {z' : Carried F}
open EchoCheck Skew.Hubs.Delayed

section

structure Reel (F : Type) [Field F] [DecidableEq F] where
  film : Film F
  dev : Device F
  start : Cabinet F
  skip : Mem Bool

namespace Reel
variable (q : Reel F)

def state (i : ℕ) := hopBack^[i] q.start

def Permitted (n i : ℕ) :=
  q.skip i = true → EchoCheck.closed (climb (q.state i)) = true ∧
    ∃ f, Pulse.Reading (armed (hopBack (q.state i))) (tap (contact (q.state i)) n) f

end Reel

end

end NR53.Front.Look
