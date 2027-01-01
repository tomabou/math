import FastLDMI.Execution.Console.Intervals

/-! # Equivalence between a physical action and a finite routine

In either direction the answer is unchanged. The ordered partition
matches the original pieces and their charges. -/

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

open Wires (Aligned)

structure Represents (b : Book p) {act : Action A} (r : Plan act)
    (c : Routine m i K Γ A) (x : Γ) : Prop where
  forward : ∀ ⦃y w⦄, r.performs y w → ∃ q, c.Run b x y q ∧ Aligned b w q
  backward : ∀ ⦃y q⦄, c.Run b x y q → ∃ w, r.performs y w ∧ Aligned b w q

abbrev Prepared (p : Bank m i K) (a : Input m i K Γ A) (x : Γ) (s : Pulse A) :=
  Locals.Stored p s (a.arg.val x) a.program

variable {s : Pulse A} {x : Γ} {a : Input m i K Γ A}

theorem Prepared.obtain_read (h : Prepared p a x s) (b : Book p) :
    ∃ q, a.Read b x s.val q ∧ Aligned b [.calc s] q := by
  obtain ⟨⟨y,t⟩,d,_⟩ := a.program.terminates p (a.arg.val x)
  have e : y = s.val := (Locals.follows h d).1
  subst y
  have u : a.Read b x s.val (t.map Listing.Instruction.line) := ⟨t,d,rfl⟩
  exact ⟨_,u,line h u⟩

theorem Prepared.read_value (h : Prepared p a x s) {y : A} {q : ProgramList b}
    (d : a.Read b x y q) : y = s.val := by
  obtain ⟨_,f,_⟩ := d
  exact (Locals.follows h f).1

theorem compute (h : Prepared p a x s) :
    Represents b (.calc s) (.compute a) x := by
  constructor
  · intro y w t
    obtain ⟨rfl,rfl⟩ := t
    exact Prepared.obtain_read h b
  · intro y q d
    change a.Read _ _ _ _ at d
    exact ⟨_,⟨Prepared.read_value h d,rfl⟩,line h d⟩

end
end FastLDMI.Console
