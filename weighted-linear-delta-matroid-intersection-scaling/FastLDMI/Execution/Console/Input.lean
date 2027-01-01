import FastLDMI.Execution.Console.Driver

/-! # Local argument formation and numerical instructions

The argument is an existing tuple of operands. The actual loads and
elementary operations are specified by a local program. -/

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

structure Input (m i : ℕ) (K Γ A : Type) where
  Context : Type
  arg : Arg m i K Γ Context
  program : Locals.Plan m i K Context A

def Input.Read (a : Input m i K Γ A) (b : Book p) (x : Γ) (y : A) (q : ProgramList b) :=
  ∃ t, a.program.Exec p (a.arg.val x) y t ∧ q = t.map Listing.Instruction.line

theorem Input.single {a : Input m i K Γ A} {x : Γ} {y z : A} {q l : ProgramList b}
    (u : a.Read b x y q) (w : a.Read b x z l) : y = z ∧ q = l := by
  obtain ⟨t,d,rfl⟩ := u
  obtain ⟨s,e,rfl⟩ := w
  obtain ⟨rfl,rfl⟩ := (Locals.Plan.exact _ _ _ _ _).mp d
  obtain ⟨rfl,rfl⟩ := (Locals.Plan.exact _ _ _ _ _).mp e
  exact ⟨rfl,rfl⟩

inductive Arithmetic (m i : ℕ) : Type → Type → Type 1
  | count : Arithmetic m i (Finset (Tips m i)) ℕ
  | zone : Arithmetic m i (ℕ × ℕ × ℕ × ℕ) Zone

def Arithmetic.machine (p : Bank m i K) : {A B : Type} → Arithmetic m i A B →
    Audit.ScalarMachine.Instruction A B
  | _,_,.count => Audit.ScalarMachine.compile (Numeric.Machine.Prog.count (Entry.Code.width m i))
  | _,_,.zone => Audit.ScalarMachine.compile (Numeric.Machine.Prog.makeZone p.n)

theorem Arithmetic.single {a : Arithmetic m i A B} {x : A} {v u : Steps.Evaluation B}
    (h : Audit.ScalarMachine.runs (a.machine p) x v)
    (g : Audit.ScalarMachine.runs (a.machine p) x u) : v = u := by
  cases a <;> simp only [machine,Audit.ScalarMachine.prog_iff] at h g <;> exact h.trans g.symm

end
end FastLDMI.Console
