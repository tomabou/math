import FastLDMI.Execution.Console.Program

/-! # Both directions for all command tags and arbitrary environments -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000
set_option linter.unusedSectionVars false

variable {Γ Δ Θ A B C K : Type} {m i n x y : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "V" => Axes T I
local notation "W" => Fin m
local notation "Mem" => Archive m i K
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}
local notation "H" => HeapTree (Entry.Code.width m i) m
local notation "R" => Request T W

theorem after_ok (b : Book p) (t : H) (r : Pg) (a : Request T W) (y : Pg) :
    Represents b (commandPlan p t y a) (after (unpack a).1) (((t,r),(unpack a).2),y) := by
  cases a with
  | reset => exact reset_ok b t .last (((t,r),()),y)
  | watch => exact watch_ok b t .last (((t,r),()),y)
  | batch => exact batch_ok b t .last (((t,r),()),y)
  | maximum => exact maximum_ok b t .last (((t,r),()),y)
  | consume v => exact consume_ok b t .last (((t,r),v),y) data
  | prepare l => exact prepare_ok b t .last (((t,r),l),y) data
  | release => exact release_ok b t .last (((t,r),()),y)
  | sizes => exact sizes_ok b .last tree (((t,r),()),y)
  | width s j f =>
    exact width_ok b .last tree (((t,r),(s,j,f)),y) (.left data)
      (.left (.right data)) (.right (.right data))
  | raise s j f d =>
    exact raise_ok b .last tree (((t,r),(s,j,f,d)),y) (.left data) (.left (.right data))
      (.left (.right (.right data))) (.right (.right (.right data)))
  | align e => exact align_ok b t .last (((t,r),e),y) e

theorem body_ok (b : Book p) (t : H) (r : Pg) (a : Request T W) :
    Represents b (machinePlan p t r a) (body (unpack a).1) ((t,r),(unpack a).2) := by
  apply thenRun
  · exact put_ok b (.right (.left .input)) ((t,r),(unpack a).2)
  · exact after_ok b t r a

theorem issue_single {t : H} {r : Pg} {a : Request T W} {y z : Pg} {q l : ProgramList b}
    (d : issue b t r a y q) (e : issue b t r a z l) : y = z ∧ q = l :=
  Routine.single d e

end
end FastLDMI.Console
