import FastLDMI.Gate.Console.Law

open Matrix LDMI LDMI.Check
namespace FastLDMI.Gate.Control
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry Console
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 430000

variable {Γ A B K : Type} {m i : ℕ}
local notation "T" => Tips m i
local notation "I" => Fin i
local notation "Pg" => Raw.Page m i K
variable {p : Bank m i K}
variable [Field K] [DecidableEq K] {b : Book p}

/-- A syntactic check on the fixed routine, independent of its operands. -/
def singleGate : {A B : Type} → Console.Gate m i K Γ A B → Bool
  | _, _, .batch _ => false
  | _, _, _ => true

def isolated : {Γ A : Type} → Routine m i K Γ A → Bool
  | _, _, .compute _ | _, _, .arithmetic _ _ => true
  | _, _, .service g _ => singleGate g
  | _, _, .bind u v => isolated u && isolated v
  | _, _, .choose _ u v => isolated u && isolated v
  | _, _, .decode _ v => isolated v

variable {R : (Fin i → ℤ) → Global.Packet (Tips m i) (Fin i) K → Prop}
    {W : Listing.Instruction b → Prop}

theorem Law.gate (s : Law b R W) (g : Console.Gate m i K Γ A B) (safe : singleGate g)
    (x : Γ) {u y} {q : ProgramList b} (e : (resolve b g x).Fire u y q) : Holds W q := by
  cases g with
  | harvest => exact s.fire .harvest (by intro; nofun) e
  | rebuild => exact s.fire .rebuild (by intro; nofun) e
  | watch a => exact s.fire (.watch (a.val x)) (by intro; nofun) e
  | batch => cases safe
  | prepare a => exact s.fire (.prepare (a.val x)) (by intro; nofun) e
  | sizes => exact s.fire .sizes (by intro; nofun) e
  | individual => exact s.fire .individual (by intro; nofun) e
  | trial a => exact s.fire (.trial (a.val x)) (by intro; nofun) e
  | advance => exact s.fire .advance (by intro; nofun) e
  | high => exact s.fire .high (by intro; nofun) e
  | low a => exact s.fire (.low (a.val x)) (by intro; nofun) e

end
end FastLDMI.Gate.Control
