import GMP.Time.Search.Boot
import GMP.Time.Search.Dock
import GMP.Time.Search.Price

/-!
# The scalar prefix program

Each calendar stores the original input together with its own data.
A prefix call retains a numerical hit tag and the complete dictionary.
The projection for the outer solver needs only the input and path tape.
-/

namespace GMP.Search.Schedule

open GMP.Cost GMP.Graphic Names Ordered Ordered.Input Change GMP.Outer

structure Plant (Z X Y : Type) where
  seed : Code Boot (Station Z)
  lower : Dock GrowKey Z X
  upper : Dock JoinKey Z Y
  enter : Code (ℕ × Station Z) (Station Z)
  bridge : Code (Station Z) (Station Z)
  release : Code (Station Z) (Board × Core)

namespace Plant

variable {Z X Y : Type} (P : Plant Z X Y)

def init (b : Board) : Run (Station Z) :=
  Cost.bind (boot b) P.seed.run

theorem init_checked : Checked Bit P.init := by
  certify_cost [boot_checked,P.seed.checked]

def visits : Rounds (Station Z) (Saved X) (Saved Y) ℕ :=
  ⟨P.lower.device Schedule.lower,P.upper.device Schedule.upper,P.enter.run,P.bridge.run⟩

theorem legal : P.visits.Checked Bit :=
  ⟨P.lower.legal _,P.upper.legal _,P.enter.checked,P.bridge.checked⟩

def finish (q : Station Z) : Run (Board × Routes.Paths) :=
  Cost.bind (P.release.run q) fun z => ret (z.1,z.2.data.paths)

theorem finish_checked : Checked Bit P.finish := by
  certify_cost [P.release.checked]

def engine : Calls.Engine (Station Z) (Saved X) (Saved Y) :=
  ⟨⟨P.init,P.init_checked⟩,P.visits,P.legal,⟨P.finish,P.finish_checked⟩⟩

end Plant
end GMP.Search.Schedule
