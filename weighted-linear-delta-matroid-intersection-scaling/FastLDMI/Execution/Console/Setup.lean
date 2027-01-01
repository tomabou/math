import FastLDMI.Execution.Console.Series

/-! # Setting up the page controller with the two executed scalar programs -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Console
open CallTree Global Subcalls Numeric Numeric.Machine Numeric.Entry
open Listing (atLabel ProgramList)
noncomputable section

set_option synthInstance.maxSize 2600
set_option maxRecDepth 3600
set_option maxHeartbeats 112000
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
open Envelope Reduction.Physical Steps Numeric.Dynamic

def Sized (D n x y : ℕ) (d : Evaluation Global.Dimensions) (s : Evaluation Margin.Settings) :=
  Audit.ScalarMachine.runs (Audit.ScalarMachine.compile sizing) (n,x,y) d ∧
  Audit.ScalarMachine.runs
    (Audit.ScalarMachine.compile (Margin.setup d.value.2.2 D 300)) d.value.2.2 s

def setupLog (d : Evaluation Global.Dimensions) (s : Evaluation Margin.Settings) : List Steps.Event :=
  ((d.events ++ [.load,.load]) ++ [.jump] ++ s.events) ++ [.jump]

theorem setup_eq (d : Evaluation Global.Dimensions) (D : ℕ) :
    setupLog d (runLimits d.value.2.2 D 300) = (afterSizing D d).events ++ [.jump] := rfl

theorem sized_iff {D : ℕ} {d : Evaluation Global.Dimensions} {s : Evaluation Margin.Settings} :
    Sized D n x y d s ↔ d = runSizing n x y ∧ s = runLimits d.value.2.2 D 300 := by
  simp only [Sized,Audit.ScalarMachine.prog_iff,runSizing,runLimits]

/-- The proofs in the type of loadedPages justify the dimension and
the allowed parameters. Neither is an additional run-time test. -/
def Prefix (P : Program) (n x y : ℕ) (b : Book p) (q : ProgramList b) :=
  ∃ d s, Sized P.degree n x y d s ∧ q = (setupLog d s).map (event b) ∧
    ∃ (hd : d.value = Global.dimensions (n,x,y))
      (hs : Margin.Chosen d.value.2.2 P.degree 300 s.value),
        loadedPages P K n x y d.value s.value hd hs = P.pages K n x y

theorem prefix_exact {P : Program} {q : ProgramList b} :
    Prefix P n x y b q ↔ q = (Operational.install P K n x y).events.map (event b) := by
  constructor
  · rintro ⟨d,s,a,z,_⟩
    refine z.trans ?_
    obtain ⟨rfl,rfl⟩ := sized_iff.mp a
    exact congrArg (List.map (event b)) (setup_eq (runSizing n x y) P.degree)
  · intro hq
    let d := runSizing n x y
    let s := runLimits d.value.2.2 P.degree 300
    have hd := (sizing_exact n x y).1
    have hs : Margin.Chosen d.value.2.2 P.degree 300 s.value := returned_chosen P n x y
    exact ⟨d,s,sized_iff.mpr ⟨rfl,rfl⟩,hq.trans (congrArg (List.map (event b)) (setup_eq d P.degree)).symm,hd,hs,
      loadedPages_eq P K n x y hd hs (preparation_exact P.degree n x y).1⟩

end
end FastLDMI.Console
