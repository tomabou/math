import FastLDMI.Execution.Console.Route
import FastLDMI.Execution.Console.Setup

/-! # The selected controller uses the routines on the ordered request list -/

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
open Envelope Reduction.Physical Steps Numeric.Dynamic

def height (P : Program) (n x y : ℕ) : 0 < rows (labels n x y) :=
  (Global.shape _ (prepareDims_chosen P.positive n x y)).vertex_pos

/-- The ordered call data used to select and run the fixed routines. -/
def route (P : Program) (l : Forest (P.pages K n x y)) :=
  activities (h:=height P n x y) (n:=n) (x:=x) (y:=y)
    (k:=P.selected K n x y) l

theorem route_ok (P : Program) (b : Book (P.selected K n x y))
    (l : Forest (P.pages K n x y)) :
    Pairing b (height P n x y) ((P.installs K n x y).pieces (v:=P.pages K n x y) l) (route P l) :=
  activities_ok (n:=n) (x:=x) (y:=y) (h:=height P n x y) b l

def Output (P : Program) (b : Book (P.selected K n x y))
    (f : Forest (P.pages K n x y)) (q : ProgramList b) :=
  ∃ u v, Prefix P n x y b u ∧ Series b (height P n x y) (route P f) v ∧ q = u ++ v

theorem output_single {P : Program} {b : Book (P.selected K n x y)}
    {f : Forest (P.pages K n x y)} {q r : ProgramList b}
    (a : Output P b f q) (d : Output P b f r) : q = r := by
  obtain ⟨u,v,c,t,rfl⟩ := a
  obtain ⟨j,k,g,h,rfl⟩ := d
  rw [prefix_exact.mp c,prefix_exact.mp g,Series.single t h]

theorem output_forward {P : Program} {b : Book (P.selected K n x y)}
    {f : Forest (P.pages K n x y)} {w : List Piece}
    (e : Sequence ((P.installs K n x y).pieces (v:=P.pages K n x y) f) w) :
    ∃ q, Output P b f q ∧
      Wires.Aligned b ((Operational.install P K n x y).events.map Piece.step ++ w) q := by
  obtain ⟨v,c,g⟩ := send (route_ok P b f) e
  exact ⟨_,⟨_,v,prefix_exact.mpr rfl,c,rfl⟩,cat (marks b _) g⟩

theorem output_backward {P : Program} {b : Book (P.selected K n x y)}
    {f : Forest (P.pages K n x y)} {q : ProgramList b} (a : Output P b f q) :
    ∃ w, Sequence ((P.installs K n x y).pieces (v:=P.pages K n x y) f) w ∧
      Wires.Aligned b ((Operational.install P K n x y).events.map Piece.step ++ w) q := by
  obtain ⟨u,v,c,g,rfl⟩ := a
  obtain ⟨w,d,e⟩ := receive (route_ok P b f) g
  rw [prefix_exact.mp c]
  exact ⟨w,d,cat (marks b _) e⟩

end
end FastLDMI.Console
