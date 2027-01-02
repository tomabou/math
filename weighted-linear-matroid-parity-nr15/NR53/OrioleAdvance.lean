import NR53.WaxwingRun
import NR53.RailContract

/-! One array access for the alert. The state and its charge are projections of the same step. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}

section

namespace Scanner
variable (p : Scanner F)

end Scanner

end

/-! The previous potential pays for a scan together with the next potential. The seven extra operations include the alert access and the history update. -/
namespace Scanner
variable (p : Scanner F)

def reserveAt (w : Look R x P) (J dim : ℕ) (ρ : Fin n → ℕ) (T : Finset ℕ) :=
  deposit w J dim p.C p.M p.A p.B p.D₁ p.E ρ T

end Scanner

end NR53.Front.Look.ScanEnv
