import FastLDMI.Execution.Stored.Table

/-! # Support of the whole instruction list at a service boundary -/

open Matrix LDMI LDMI.Check
namespace FastLDMI.Saved
open Global Global.Concrete Global.Spiral CallTree Subcalls Numeric Numeric.Entry Numeric.Dynamic
open Global.Slate Global.Finder Global.Spoke CellAudit
noncomputable section

set_option synthInstance.maxSize 2900
set_option maxRecDepth 4300
set_option maxHeartbeats 370000
set_option linter.unusedSectionVars false

variable {A B C X Y K V W T I : Type} {m i n x y N u : ℕ}
variable [DecidableEq V] [DecidableEq W] [Field K] {σ : Slate.Solver K}
open Global.Cache Roster
local notation "Rows" => Tips m i
local notation "Cols" => Fin i
local notation "Pos" => Axes (Tips m i) (Fin i)
local notation "SlotsT" => Cache.Aux (Tips m i) (Fin i) n
local notation "MemT" => Archive m i K
variable {P : Cargo (Tips m i) (Fin i) K → Prop} {Q : Cache.Rig.Exposed (Tips m i) (Fin i) K → Prop}

variable [DecidableEq K] {p : Bank m i K} {b : Book p} {f : Roster.Action m i K}

variable {h : Matches b f} {l k : Listing.ProgramList b}

def Covered (h : Matches b f) (P : Cargo Rows Cols K → Prop)
    (Q : Rig.Exposed Rows Cols K → Prop) (l : Listing.ProgramList b) :=
  ∀ t ∈ l, Supported P Q (h.emit t)

theorem Covered.next (e : Covered h P Q l) (d : Covered h P Q k) :
    Covered h P Q (l ++ k) := by
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact e w hw
  exact d w hw

theorem Covered.mark (e : Steps.Event) :
    Covered h P Q [Console.event b e] := by
  intro w ew
  rw [List.mem_singleton.mp ew]
  trivial

theorem Covered.events (u : List Steps.Event) :
    Covered h P Q (u.map (Console.event b)) := by
  intro w e
  obtain ⟨x,_,g⟩ := List.mem_map.mp e
  rw [← g]
  trivial

theorem Stable.fire (a : Stable b P Q) (h : Matches b f)
    (z : Listing.Label i) {x : (Listing.atLabel b z).Source}
    {y : (Listing.atLabel b z).Target}
    (p : Need P b z x) (r : (Console.Link.on (b:=b) z).Fire x y l) :
    Covered h P Q l := by
  obtain ⟨u,e,w⟩ := r
  obtain ⟨v,t⟩ := a z
  have q : (Listing.atLabel b z).body.run x y u := by
    unfold Wires.compiled at e
    exact Wires.build_exact.mp (Wires.Direct.exact_device.mp e)
  intro j g
  rw [w] at g
  obtain ⟨i,k,m⟩ := List.mem_map.mp g
  rw [← m]
  cases i with
  | unit => trivial
  | feed y₀ => exact t x y u p q y₀ k

end
end FastLDMI.Saved
