import NR15.Tier.UeRun
import NR15.Flag.Reprice
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest
open NR15.Small.Screen.Dual.Forecast.Sprint Classical
variable {F : Type} [Field F] [DecidableEq F]

theorem hot_exists (F : Type) [Field F] [DecidableEq F] :
    ∃ solver : Sparse.Input F → Sparse.Stage F, HotSolves solver := by
  obtain ⟨fast,t⟩ := exists_swift F
  obtain ⟨old,u⟩ := NR15.Flag.Inspect.available F
  exact ⟨fun x => if fitsJump x then fast x else old x,fast,old,t,u,fun _ => rfl⟩

def hot (F : Type) [Field F] [DecidableEq F] := (hot_exists F).choose

theorem hot_solves (F : Type) [Field F] [DecidableEq F] :
    HotSolves (hot F) := (hot_exists F).choose_spec

end NR53.Repair.Actual.Forest
