import GMP.Sunrise.Programs
import GMP.Panels.Direction.Geometry
import GMP.Mid.Finish
import GMP.Third.Finish
import GMP.Panels.Schedule.Bridge
import GMP.Time.Search

/-!
# Assembling a uniform solver on the original input

The ordered search and all batch procedures are independent of the two
graph dimensions. The program chooses its branch inside the execution.
-/

namespace GMP

open Panels

theorem combine (three : Shelf.Conditional .third) :
    ∃ p : Shelf.Programs, Solves (Capped.solver (Shelf.backend p Search.U1.methods)) :=
  Shelf.solver_of_clients Search.U1.nonneg Search.U1.correct
    Records.short_program Press.two_name_program three
    Sunrise.plain_program Sunrise.packed_program

theorem suffices_third (supply : Third.Provides) : Target := by
  obtain ⟨p,solved⟩ := combine (Third.program supply)
  exact ⟨_,solved⟩

end GMP
