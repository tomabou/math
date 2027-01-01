import FastLDMI.Execution.Wires.Unique

/-! # Operands at the physical command interface

Only the displayed projections and the wiring of fields are available.
The two record adapters are used just in front of the paid commit.
They specify the seven sources for its loads. No table is copied here. -/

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

inductive Arg (m i : ℕ) (K : Type) : Type → Type → Type 1
  | input {Γ} : Arg m i K Γ Γ
  | left {Γ A B} : Arg m i K Γ (A × B) → Arg m i K Γ A
  | right {Γ A B} : Arg m i K Γ (A × B) → Arg m i K Γ B
  | pair {Γ A B} : Arg m i K Γ A → Arg m i K Γ B → Arg m i K Γ (A × B)
  | field {Γ A B} : Locals.Lens m i K A B → Arg m i K Γ A → Arg m i K Γ B
  | old {Γ A B} : Arg m i K Γ A → Arg m i K (Γ × B) A
  | off {Γ} : Arg m i K Γ Bool
  | high {Γ} : Arg m i K Γ Zone → Arg m i K Γ Bool
  | marked {Γ} : Arg m i K Γ Zone → Arg m i K Γ Bool
  | output {Γ} : Arg m i K Γ (Raw.Page m i K) → Arg m i K Γ (Archive m i K) →
      Arg m i K Γ (Raw.Page m i K)
  | clear {Γ} : Arg m i K Γ (Raw.Page m i K) → Arg m i K Γ (Archive m i K) →
      Arg m i K Γ (Raw.Page m i K)

def Arg.val : {Γ A : Type} → Arg m i K Γ A → Γ → A
  | _,_,.input,x => x
  | _,_,.left a,x => (a.val x).1
  | _,_,.right a,x => (a.val x).2
  | _,_,.pair a b,x => (a.val x,b.val x)
  | _,_,.field f a,x => f.get (a.val x)
  | _,_,.old a,x => a.val x.1
  | _,_,.off,_ => false
  | _,_,.high a,x => (a.val x).high
  | _,_,.marked a,x => (a.val x).marked
  | _,_,.output a b,x => Global.output (a.val x) (b.val x)
  | _,_,.clear a b,x => Global.cleared (a.val x) (b.val x)

end
end FastLDMI.Console
