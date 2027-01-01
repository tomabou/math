import FastLDMI.Execution.Console.Storage

/-! # Dispatching release and align -/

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

def release (r : Arg m i K Γ Pg) : Routine m i K Γ Pg :=
  .decode (.field .phase r)
    (.choose (.high .last)
      (put (.clear (.old r) (.field .mem (.old r))))
      (.bind (.compute ⟨Mem × (I → ℤ),.pair (.field .mem (.old r)) (.field .digits (.old r)),
          Locals.panel .release (.snd .arg) (.fst .arg)⟩)
        (put (.clear (.old (.old r)) .last))))

def align (r : Arg m i K Γ Pg) : Routine m i K Γ Pg :=
  .compute ⟨Pg,r,.read (.collect .arg)⟩

theorem release_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) : Represents b (commandPlan p t (r.val x) .release) (release r) x := by
  apply openSome (v:=.field .phase r)
  intro z
  apply select (b:=b) (x:=(x,z)) (v:=.high .last)
  · exact put_ok b (.clear (.old r) (.field .mem (.old r))) (x,z)
  · apply thenRun
    · apply compute
      exact .release _ _
    · intro y
      exact put_ok b (.clear (.old (.old r)) .last) ((x,z),y)

theorem align_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) (e) :
    Represents b (commandPlan p t (r.val x) (.align e)) (align r) x := by
  apply compute
  exact .align _

end
end FastLDMI.Console
