import FastLDMI.Execution.Console.Routine

/-! # Determinism includes every emitted service operand -/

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

theorem Routine.single {c : Routine m i K Γ A} {x : Γ} {y z : A} {q l : ProgramList b}
    (u : c.Run b x y q) (w : c.Run b x z l) : y = z ∧ q = l := by
  induction c generalizing q l with
  | compute a => exact Input.single u w
  | service g a =>
    obtain ⟨s,r,t,d,f,rfl⟩ := u
    obtain ⟨s',r',t',d',f',rfl⟩ := w
    obtain ⟨rfl,rfl⟩ := Input.single d d'
    obtain ⟨rfl,rfl⟩ := Link.single f f'
    exact ⟨rfl,rfl⟩
  | arithmetic c a =>
    obtain ⟨s,r,t,d,f,rfl,rfl⟩ := u
    obtain ⟨s',r',t',d',f',rfl,rfl⟩ := w
    obtain ⟨rfl,rfl⟩ := Input.single d d'
    obtain rfl := Arithmetic.single f f'
    exact ⟨rfl,rfl⟩
  | bind a c h k =>
    obtain ⟨s,r,t,d,f,rfl⟩ := u
    obtain ⟨s',r',t',d',f',rfl⟩ := w
    obtain ⟨rfl,rfl⟩ := h d d'
    obtain ⟨rfl,rfl⟩ := k f f'
    exact ⟨rfl,rfl⟩
  | choose a c d h k =>
    obtain ⟨r,f,rfl⟩ := u
    obtain ⟨r',f',rfl⟩ := w
    split at f
    · split at f'
      · obtain ⟨rfl,rfl⟩ := h f f'
        exact ⟨rfl,rfl⟩
      · contradiction
    · split at f'
      · contradiction
      · obtain ⟨rfl,rfl⟩ := k f f'
        exact ⟨rfl,rfl⟩
  | decode a c h =>
    obtain ⟨s,t,d,f,rfl⟩ := u
    obtain ⟨s',t',d',f',rfl⟩ := w
    obtain rfl := Option.some.inj (d.symm.trans d')
    obtain ⟨rfl,rfl⟩ := h f f'
    exact ⟨rfl,rfl⟩

end
end FastLDMI.Console
