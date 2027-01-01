import FastLDMI.Execution.Console.Storage

/-! # Counting the active tips and choosing whether to rebuild -/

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

def zone (r : Arg m i K Γ Pg) : Routine m i K Γ Zone :=
  .bind (.arithmetic .count ⟨Finset T,.field .active (.field .mem r),.read (.collect .arg)⟩)
    (.arithmetic .zone ⟨ℕ,.last,Locals.arguments .arg⟩)

def rebuild (r : Arg m i K Γ Pg) (z : Arg m i K Γ Zone) (a : Arg m i K Γ Mem) :
    Routine m i K Γ Pg :=
  .bind (.compute ⟨Mem,a,Locals.blank .arg⟩) <|
  .bind (.compute ⟨Mem × Mat V K,.pair .last (.field .seed (.old r)),
    Locals.restore (.snd .arg) (.fst .arg)⟩) <|
  .bind (.service .rebuild ⟨Mem × Mat V K,.pair (.old .last) .last,
    Locals.prepareBuild (.fst .arg) (.snd .arg)⟩) <|
  .compute ⟨Pg × Zone × Mem × Mat V K × Square T I K × Cargo T I K,
    .pair (.old (.old (.old r))) (.pair (.old (.old (.old z)))
      (.pair (.old (.old .last)) (.pair (.old .last) .last))),
    Locals.upper (.fst .arg) (.fst (.snd .arg)) (.fst (.snd (.snd .arg)))
      (.fst (.snd (.snd (.snd .arg)))) (.snd (.snd (.snd (.snd .arg))))⟩

def reset (r : Arg m i K Γ Pg) : Routine m i K Γ Pg :=
  .bind (zone r) <|
  .bind (.compute ⟨Mem,.field .mem (.old r),Locals.reset .arg⟩) <|
  .choose (.high (.old .last))
    (rebuild (.old (.old r)) (.old .last) .last)
    (.compute ⟨Pg × Zone × Mem,.pair (.old (.old r)) (.pair (.old .last) .last),
      Locals.start (.fst .arg) (.fst (.snd .arg)) (.snd (.snd .arg))⟩)

theorem reset_ok (b : Book p) (t : H) (r : Arg m i K Γ Pg) (x : Γ) :
    Represents b (commandPlan p t (r.val x) .reset) (reset r) x := by
  apply thenRun
  · apply thenRun
    · apply arithmetic
      · exact .count _
      · rfl
    · intro j
      apply arithmetic
      · exact .zone j
      · rfl
  intro z
  apply thenRun
  · apply compute
    exact .reset _
  intro a
  apply select (b:=b) (x:=((x,z),a)) (v:=.high (.old .last))
  · apply thenRun
    · apply compute
      exact .blank a
    intro y
    apply thenRun
    · apply compute
      exact .restore y _
    intro Z
    apply thenRun
    · apply service (b:=b) (g:=.rebuild) (x:=((((x,z),a),y),Z))
      exact .build y Z
    intro G
    apply compute
    exact .upper _ z y Z G
  · apply compute
    exact .start _ z a

end
end FastLDMI.Console
