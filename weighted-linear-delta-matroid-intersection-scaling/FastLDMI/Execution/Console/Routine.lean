import FastLDMI.Execution.Console.Input

/-! # Finite programs for command execution

The scope extends by one result at bind and by the non-empty payload
at decode. The continuation is always a subtree. The constructor for
a call fixes both the service selector and its argument program. -/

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

inductive Routine (m i : ℕ) (K : Type) : Type → Type → Type 1
  | compute {Γ A} : Input m i K Γ A → Routine m i K Γ A
  | service {Γ A B} : Gate m i K Γ A B → Input m i K Γ A → Routine m i K Γ B
  | arithmetic {Γ A B} : Arithmetic m i A B → Input m i K Γ A → Routine m i K Γ B
  | bind {Γ A B} : Routine m i K Γ A → Routine m i K (Γ × A) B → Routine m i K Γ B
  | choose {Γ A} : Arg m i K Γ Bool → Routine m i K Γ A → Routine m i K Γ A →
      Routine m i K Γ A
  | decode {Γ A B} : Arg m i K Γ (Option A) → Routine m i K (Γ × A) B → Routine m i K Γ B

def event (b : Book p) (e : Steps.Event) : Listing.Instruction b := .outer (.control e)

def Routine.Run (b : Book p) : {Γ A : Type} → Routine m i K Γ A → Γ → A → ProgramList b → Prop
  | _,_,.compute a,x,y,l => a.Read b x y l
  | _,_,.service g a,x,y,l =>
      ∃ u q v, a.Read b x u q ∧ (resolve b g x).Fire u y v ∧
        l = q ++ [event b .jump] ++ v ++ [event b .jump]
  | _,_,.arithmetic c a,x,y,l =>
      ∃ u q v, a.Read b x u q ∧ Audit.ScalarMachine.runs (c.machine p) u v ∧
        y = v.value ∧ l = q ++ [event b .jump] ++ v.events.map (event b)
  | _,_,.bind a c,x,y,l =>
      ∃ u q v, a.Run b x u q ∧ c.Run b (x,u) y v ∧ l = q ++ [event b .store] ++ v
  | _,_,.choose a c d,x,y,l =>
      ∃ q, (if a.val x then c.Run b x y q else d.Run b x y q) ∧
        l = [event b .load,event b .branch] ++ q
  | _,_,.decode a c,x,y,l =>
      ∃ u q, a.val x = some u ∧ c.Run b (x,u) y q ∧
        l = [event b .tag,event b .branch,event b .load] ++ q

end
end FastLDMI.Console
