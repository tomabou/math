import FastLDMI.Execution.Console.Storage

/-! # Computing sizes and testing a proposed width -/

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

def answer (r : Arg m i K Γ Pg) : Routine m i K (Γ × (W → ℕ)) Pg :=
  .compute ⟨Pg × (W → ℕ),.pair (.old r) .last,Locals.answer (.fst .arg) (.snd .arg)⟩

def sizes (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) : Routine m i K Γ Pg :=
  .bind (.service .sizes ⟨Pg × H,.pair r t,Locals.size (.snd .arg) (.fst .arg)⟩)
    (answer r)

def ask {E : Type} (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) (s : Arg m i K Γ (Finset W))
    (f : Arg m i K Γ (W → E)) :
    Input m i K Γ (Global.Scene T I K W × (W → E)) :=
  ⟨Pg × H × Finset W × (W → E),.pair r (.pair t (.pair s f)),
    Locals.ask (.fst (.snd .arg)) (.fst .arg) (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))⟩

def width (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) (s : Arg m i K Γ (Finset W))
    (ind : Arg m i K Γ Bool) (f : Arg m i K Γ (W → Option ℕ)) : Routine m i K Γ Pg :=
  .bind (.choose ind
    (.service .individual (ask r t s f))
    (.decode (.field .phase r)
      (.service (.trial .last) (ask (.old r) (.old t) (.old s) (.old f)))))
    (answer r)

theorem sizes_ok (b : Book p) (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) (x : Γ) :
    Represents b (commandPlan p (t.val x) (r.val x) .sizes) (sizes r t) x := by
  apply thenRun
  · apply service (b:=b) (g:=.sizes) (x:=x)
    exact .size _ _
  · intro y
    apply compute
    exact .write _ y

theorem width_ok (b : Book p) (r : Arg m i K Γ Pg) (t : Arg m i K Γ H) (x : Γ) (s : Arg m i K Γ (Finset W)) (ind : Arg m i K Γ Bool)
    (f : Arg m i K Γ (W → Option ℕ)) :
    Represents b (commandPlan p (t.val x) (r.val x) (.width (s.val x) (ind.val x) (f.val x)))
      (width r t s ind f) x := by
  apply thenRun
  · apply select (v:=ind)
    · apply service (b:=b) (g:=.individual) (x:=x)
      exact .query _ _ _ _
    · apply openSome (v:=.field .phase r)
      intro z
      apply service (b:=b) (g:=.trial .last) (x:=(x,z))
      exact .query _ _ _ _
  · intro y
    apply compute
    exact .write _ y

end
end FastLDMI.Console
