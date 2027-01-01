import FastLDMI.Execution.Stored.Covered
import FastLDMI.Execution.Locals.Exact

/-! # Cache operands of the local scripts -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {K : Type} {m i : ℕ}
variable [Field K]
open Global.Cache Roster
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

variable [DecidableEq K] {p : Bank m i K} {b : Book p} {f : Roster.Action m i K}

variable {Γ Δ Θ A B C : Type} {h : Matches b f} {l k : Listing.ProgramList b}
open Boundary (Script Tape)

def Tidy (P : Cargo (Tips m i) (Fin i) K → Prop) (t : Tape m i K) := ∀ a ∈ t, SafeLine P a

variable {a c : Tape m i K}

theorem Tidy.append (ha : Tidy P a) (hc : Tidy P c) : Tidy P (a ++ c) := by
  intro w e
  rcases List.mem_append.mp e with e | e
  · exact ha _ e
  exact hc _ e

theorem Tidy.unit (z : Boundary.UnitOp) (ha : Tidy P a) :
    Tidy P (Boundary.Line.unit z :: a) := by
  intro w e
  rcases List.mem_cons.mp e with e | e
  · rw [e]
    trivial
  exact ha _ e

theorem Tidy.read (r : Locals.Read m i K Γ A) (x : Γ) :
    Tidy P (Locals.Read.run p r x).tape := by
  cases r <;> simp [Tidy,Locals.Read.run,Script.slot,Script.left,Script.right,Script.present,
    Script.pair,Script.get,Script.bit,Script.add,Script.sub,Script.neg,Script.half,Script.zero,
    Script.truth,SafeLine]

theorem Tidy.seal (r : Locals.Seal m i K Γ A) (x : Γ) :
    Tidy P (Locals.Seal.run p r x).tape := by
  cases r <;> simp [Tidy,Locals.Seal.run,Script.build,SafeLine]

theorem Tidy.rows (a : Axis B) (r : B → Script p A) (hr : ∀ j, Tidy P (r j).tape) :
    Tidy P (Script.rows r a) := by
  refine unit _ (unit _ (unit _ ?_))
  generalize a.indices = l
  induction l with
  | nil => exact unit _ (by simp [Tidy])
  | cons j l ih =>
    rw [Script.sweep,List.append_assoc,List.append_assoc]
    exact unit _ (unit _ ((hr j).append (unit _ (unit _ ih))))

end
end FastLDMI.Saved
