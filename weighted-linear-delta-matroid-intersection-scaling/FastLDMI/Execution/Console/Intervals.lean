import FastLDMI.Execution.Console.Determinism

/-! # Joining consecutive intervals without inspecting their contents -/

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

open Wires

variable {u v : List Piece} {q l : ProgramList b}

theorem interval {e : Piece} (h : Slice b e q) : Aligned b [e] q := by
  have a : List.Forall₂ (Slice b) [e] [q] := .cons h .nil
  have r := assemble a
  rw [List.flatten_cons,List.flatten_nil,List.append_nil] at r
  exact aligned_iff.mpr (drives_iff.mp r)

theorem cat (a : Aligned b u q) (c : Aligned b v l) : Aligned b (u ++ v) (q ++ l) := by
  obtain ⟨s,d,rfl,_⟩ := a.parts
  obtain ⟨t,f,rfl,_⟩ := c.parts
  rw [← List.flatten_append]
  exact aligned_iff.mpr (drives_iff.mp (assemble (concat d f)))

theorem outer (b : Book p) {e : Piece} {u} (h : simple e = some u) :
    Aligned b [e] [.outer u] :=
  interval ⟨_,.simpleStep h,_,.cons (.outer u) .nil,rfl⟩

theorem mark (b : Book p) (e : Steps.Event) : Aligned b [.step e] [event b e] :=
  outer b rfl

theorem marks (b : Book p) (w : List Steps.Event) :
    Aligned b (w.map Piece.step) (w.map (event b)) := by
  induction w with
  | nil => exact aligned_iff.mpr (drives_iff.mp ⟨[],.nil,[],.nil,rfl⟩)
  | cons e w ih => exact cat (mark b e) ih

theorem lines (b : Book p) (t : Boundary.Tape m i K) :
    ∃ l, List.Forall₂ (Block b) (t.map Boundary.Op.instruction) l ∧
      t.map Listing.Instruction.line = l.flatten := by
  induction t with
  | nil => exact ⟨[],.nil,rfl⟩
  | cons x xs ih =>
    obtain ⟨l,c,g⟩ := ih
    exact ⟨_,.cons (.line x) c,by rw [List.map_cons,g]; rfl⟩

theorem line {a : Input m i K Γ A} {x : Γ} {y : A}
    {s : Pulse A} (h : Locals.Stored p s (a.arg.val x) a.program) (d : a.Read b x y q) :
    Aligned b [.calc s] q := by
  obtain ⟨t,r,rfl⟩ := d
  exact interval ⟨_,.step h r,lines b t⟩

end
end FastLDMI.Console
