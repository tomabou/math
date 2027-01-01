import FastLDMI.Execution.Console.Storage

/-! # Dispatching maximum, consume and prepare -/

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

def maximum (r : Arg m i K Γ Pg) : Routine m i K Γ Pg :=
  .bind (.compute ⟨Mem × (I → ℤ),.pair (.field .mem r) (.field .digits r),
    Locals.panel .maximum (.snd .arg) (.fst .arg)⟩)
    (put (.output (.old r) .last))

def consume (r : Arg m i K Γ Pg) (v : Arg m i K Γ Bool) : Routine m i K Γ Pg :=
  .bind (.compute ⟨Mem × (I → ℤ) × Bool,.pair (.field .mem r) (.pair (.field .digits r) v),
    Locals.consume (.fst (.snd .arg)) (.snd (.snd .arg)) (.fst .arg)⟩)
    (put (.output (.old r) .last))

def prepare (r : Arg m i K Γ Pg) (l : Arg m i K Γ ℕ) : Routine m i K Γ Pg :=
  .bind (.service (.prepare (.field .digits r)) ⟨Mem × ℕ,.pair (.field .mem r) l,
    .read (.pair (.fst .arg) (.snd .arg))⟩)
    (put (.output (.old r) .last))

theorem maximum_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) : Represents b (commandPlan p t (r.val x) .maximum) (maximum r) x := by
  apply thenRun
  · apply compute
    exact .maximum _ _
  · intro v
    exact put_ok b (.output (.old r) .last) (x,v)

theorem consume_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) (v : Arg m i K Γ Bool) :
    Represents b (commandPlan p t (r.val x) (.consume (v.val x))) (consume r v) x := by
  apply thenRun
  · apply compute
    exact .consume _ _ _
  · intro y
    exact put_ok b (.output (.old r) .last) (x,y)

theorem prepare_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) (l : Arg m i K Γ ℕ) :
    Represents b (commandPlan p t (r.val x) (.prepare (l.val x))) (prepare r l) x := by
  apply thenRun
  · apply service (b:=b) (g:=.prepare (.field .digits r)) (x:=x)
    exact .prepare _ _
  · intro y
    exact put_ok b (.output (.old r) .last) (x,y)

end
end FastLDMI.Console
