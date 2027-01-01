import FastLDMI.Audit.Whole.Public
import FastLDMI.Execution.Number.Physical

/-!
# Connecting the setup interpreter to the full reduction

Setup sizes the instance, computes the scheduling parameters, and hands
both results to the controller. The log is observational. An instruction
cannot read the log or use the cost to choose a value or a branch.
-/

open LDMI
namespace FastLDMI.Operational
open Global Steps Envelope Reduction.Physical
noncomputable section

set_option synthInstance.maxSize 2500
set_option maxRecDepth 3500
set_option maxHeartbeats 300000

variable {K : Type} [Field K] {z : K → Bool} {n x y : ℕ}

structure Installation (n x y : ℕ) (K : Type) where
  events : List Steps.Event
  pages : Backend n x y K

/-- Sizing is done once. Its result is retained for the page controller.
The last instruction moves to the reduction program. -/
def install (P : Program) (K : Type) [Field K] [DecidableEq K] (n x y : ℕ) :
    Installation n x y K :=
  let d := runSizing n x y
  let r := afterSizing P.degree d
  ⟨r.events ++ [.jump],
    loadedPages P K n x y d.value r.value (sizing_exact n x y).1 (returned_chosen P n x y)⟩

/-- A finite diagnostic trace. Its fields contain operations. The tape
also contains the derivations of the invocations, including the actual
input, output and elapsed time of each nested computation. -/
structure Transcript {X S : Type} {m : ℕ} (p : Scaling.Routines X S m) where
  setup : List Steps.Event
  tape : Whole.Tape p

def Transcript.cost {X S : Type} {m : ℕ} {p : Scaling.Routines X S m}
    (l : Transcript p) : ℕ :=
  l.setup.length + Whole.ticks l.tape

abbrev Record (P : Program) (test : ZeroOracle z) (n x y : ℕ) :=
  letI := test.equality
  Transcript (calls (install P K n x y).pages)

/-- Execution starts on the supplied arrays. Neither the skew condition
nor a solution predicate nor the claimed time bound occurs in the rule. -/
def run (P : Program) (test : ZeroOracle z) (J : IntegerInput n x y K)
    (s : LDMI.Result n x y) (l : Record P test n x y) : Prop :=
  letI := test.equality
  let a := install P K n x y
  l.setup = a.events ∧ Whole.outer a.pages J s l.tape

end
end FastLDMI.Operational

