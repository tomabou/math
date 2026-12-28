import GMP.Time.Search.Agenda
import GMP.Time.Search.Regulation

/-!
# Refinement of a scheduled prefix

The proof uses physical coverage for the two calendars and the
verified local mutation bounds. No count for the length of a dense
rectangle enters the bound on the program.
-/

namespace GMP.Search.Schedule.Agenda

open GMP.Cost GMP.Graphic UMP.HI Names Ordered Ordered.Input Change GMP.Outer

variable {Z X Y : Type} {P : Plant Z X Y} {n m : ℕ}
    {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m} (A : Agenda P G s)

def sim : (P.visits.lift (Names.decode n m)).Realization
    (machine G.matrix s) (valid G.matrix s) where
  view := Station.view G s
  before := A.before
  lower := A.lower
  upper := A.upper
  law := law A.independent
  enter _ _ ok r :=
    ⟨congrArg (Core.view G s) (A.enter ok r).1,(A.enter ok r).2.1⟩
  bridge _ _ ok r :=
    ⟨congrArg (Core.view G s) (A.bridge ok r).1,(A.bridge ok r).2.1⟩
  advance := A.advance
  lowerStore k := (A.low k).storage (lower_matches A.independent k)
  upperStore k := (A.high k).storage (upper_matches A.independent k)
  discovery := A.discovery
  contact _ _ ok r := by
    obtain ⟨_,state,window⟩ := A.contact ok r
    exact ⟨_,state.directory.physical.represents Names.injective,window⟩

private theorem amount {q p : Station Z} {fee : ℕ}
    (same : p.core = q.core)
    (cost : fee + A.reserve p ≤ A.reserve q + A.budget) :
    fee + p.price G s A.reserve ≤ q.price G s A.reserve + allowance A.budget := by
  unfold Station.price allowance
  rw [same]
  omega

theorem paid : Rounds.Prices A.sim (Station.price G s A.reserve) (allowance A.budget) where
  enter _ _ ok r := A.amount (A.enter ok r).1 (A.enter ok r).2.2
  lower k := (A.low k).pays (lower_matches A.independent k) (A.sim.lowerCover k)
  bridge _ _ ok r := A.amount (A.bridge ok r).1 (A.bridge ok r).2.2
  upper k := (A.high k).pays (upper_matches A.independent k) (A.sim.upperCover k)

end GMP.Search.Schedule.Agenda
