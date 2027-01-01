import FastLDMI.Execution.Console.Storage

/-! # Using the current weights when watching or running a batch -/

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

def watch (r : Arg m i K Γ Pg) : Routine m i K Γ Pg :=
  .decode (.field .extra r)
    (.bind (.service (.watch (.field .digits (.old r)))
      ⟨Mem × Extra T I K,.pair (.field .mem (.old r)) .last,
       .read (.pair (.fst .arg) (.snd .arg))⟩)
      (.compute ⟨Pg × Packet T I K,.pair (.old (.old r)) .last,
        Locals.report (.fst .arg) (.snd .arg)⟩))

theorem watch_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) :
    Represents b (commandPlan p t (r.val x) .watch) (watch r) x := by
  apply openSome (v:=.field .extra r)
  intro e
  apply thenRun
  · apply service (b:=b) (g:=.watch (.field .digits (.old r))) (x:=(x,e))
    exact .band _ e
  · intro a
    apply compute
    exact .report _ a

def batch (r : Arg m i K Γ Pg) : Routine m i K Γ Pg :=
  .decode (.field .extra r)
    (.bind (.service (.batch (.field .digits (.old r)))
      ⟨Mem × Extra T I K,.pair (.field .mem (.old r)) .last,
       .read (.pair (.fst .arg) (.snd .arg))⟩)
      (.compute ⟨Pg × Packet T I K,.pair (.old (.old r)) .last,
        Locals.report (.fst .arg) (.snd .arg)⟩))

theorem batch_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) :
    Represents b (commandPlan p t (r.val x) .batch) (batch r) x := by
  apply openSome (v:=.field .extra r)
  intro e
  apply thenRun
  · apply service (b:=b) (g:=.batch (.field .digits (.old r))) (x:=(x,e))
    exact .band _ e
  · intro a
    apply compute
    exact .report _ a

end
end FastLDMI.Console
