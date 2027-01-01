import FastLDMI.Execution.Stored.Script
import FastLDMI.Audit.Carry.Public

/-! # The complete issued transcript has a presentation by finite records -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

open Audit.ListingErase Reduction.Physical
variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}
    {a : IntegerAlgorithm} {test : ZeroOracle z}
    {J : IntegerInput n x y K} {s t : LDMI.Result n x y}
    {r : ExecutionLog a test n x y} {q l : Roster.Transcript n x y K}

theorem listed {m i : ℕ} [DecidableEq K] {p : Bank m i K} {b : Book p}
    {f : Roster.Action m i K} {h : Roster.Matches b f} {l : Listing.ProgramList b}
    {P : Cargo (Tips m i) (Fin i) K → Prop}
    {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}
    (e : Covered h P Q l) : ∀ v ∈ h.many l, Supported P Q v := by
  intro v g
  obtain ⟨u,w,k⟩ := List.mem_map.mp g
  rw [← k]
  exact e _ w

theorem carried (u : Active a test n x y) (e : Roster.Executes a test J s q) :
    Ready test n x y q ∧ ∃ d : Script n x y K, decode test n x y d = q := by
  letI := test.equality
  obtain ⟨l,j,v⟩ := e
  obtain ⟨f,c,o⟩ := j
  obtain ⟨i,k,w,t,g⟩ := o
  have r := Roster.exact_action a K n x y
  have a₀ : Works (clockBook a K n x y) (solver n x y K) (slots n x y) := u
  have y₀ := a₀.support r (js:=Console.route (machine a) f)
    (fun _ _ _ _ h => (Audit.Carry.command c a₀.pages h).1) t
  rw [← v]
  rw [g,Console.prefix_exact.mp w]
  have h := (Covered.events (Operational.install (machine a) K n x y).events).next y₀
  exact ⟨listed h,all (listed (h.transport (fun _ b => b.finite)))⟩

end
end FastLDMI.Saved
