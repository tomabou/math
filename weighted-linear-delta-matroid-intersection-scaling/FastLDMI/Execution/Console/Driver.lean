import FastLDMI.Execution.Console.Dispatch

/-! # Matching an actual call to the driver's emitted interval -/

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

variable {d : Link b A B} {x : A} {y : B} {q : ProgramList b}

theorem Link.interval (u : d.Fire x y q) (g : Paid d.op x) (h : g.result = y) :
    Wires.Slice b (.task d.op x g) q := by
  cases d with
  | on z =>
    obtain ⟨l,j,rfl⟩ := u
    subst y
    let job : Job := ⟨_,_,(atLabel b z).op,x,g⟩
    have r : Wires.Serves (atLabel b z) job l := ⟨_,_,rfl,j⟩
    exact ⟨_,.service (permitted b z) g,_,.cons (.service r) .nil,
      by simp only [List.flatten_cons,List.flatten_nil,List.append_nil]⟩

theorem Link.forward (g : Paid d.op x) :
    ∃ q, d.Fire x g.result q ∧ Wires.Slice b (.task d.op x g) q := by
  cases d with
  | on z =>
    obtain ⟨l,u,_⟩ := ((Wires.implements (atLabel b z)).exact _ _ _).mp g.run
    have h : (Link.on (b:=b) z).Fire x g.result (Listing.emit b z l) := ⟨l,u,rfl⟩
    exact ⟨_,h,Link.interval h g rfl⟩

theorem Link.backward (u : d.Fire x y q) :
    ∃ g : Paid d.op x, y = g.result ∧ Wires.Slice b (.task d.op x g) q := by
  suffices h : d.op x y (Listing.time q) by
    let g : Paid d.op x := ⟨y,_,h⟩
    exact ⟨g,rfl,Link.interval u g rfl⟩
  cases d with
  | on z =>
    obtain ⟨l,j,rfl⟩ := u
    exact ((Wires.implements (atLabel b z)).exact _ _ _).mpr ⟨l,j,Wires.emit_cost _ _ _⟩

end
end FastLDMI.Console
