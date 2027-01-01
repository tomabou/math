import FastLDMI.Execution.Console.Compose

/-! # Loading the problem, obtaining a forest and reading the result -/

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

def Arg.last : Arg m i K (Γ × A) A := .right .input

def put (r : Arg m i K Γ Pg) : Routine m i K Γ Pg :=
  .compute ⟨Pg,r,Locals.commit .arg⟩

def start (h : 0 < m) : Routine m i K (CallTree.Launch m i K) Pg :=
  .compute ⟨_,.input,Locals.boot h .arg⟩

def forest : Routine m i K Pg (Canopy W I K) :=
  .service .harvest ⟨_,.input,Locals.forest .arg⟩

def bits : Routine m i K Pg (I → Bool) :=
  .compute ⟨_,.input,Locals.bits .arg⟩

theorem put_ok (b : Book p) (r : Arg m i K Γ Pg) (x : Γ) :
    Represents b (.calc (Global.commit (r.val x))) (put r) x := by
  apply compute
  exact .register _

theorem start_ok (b : Book p) (h : 0 < m) (z : CallTree.Launch m i K) :
    Represents b ((installed h p).mount z) (start h) z := by
  apply compute
  exact .boot h z

theorem forest_ok (b : Book p) (h : 0 < m) (x : Pg) :
    Represents b ((installed h p).forest x) forest x := by
  apply service (b:=b) (g:=.harvest) (x:=x)
  exact .forest x

theorem bits_ok (b : Book p) (h : 0 < m) (x : Pg) :
    Represents b ((installed h p).read x) bits x := by
  apply compute
  exact .answer x

end
end FastLDMI.Console
