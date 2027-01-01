import FastLDMI.Execution.Stored.Line

/-! # A service alphabet without cache callbacks in the stored arguments -/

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

/-- The additional size n is the selected number of auxiliary slots. -/
inductive Instruction (m i : ℕ) (K : Type) (n : ℕ) where
  | outer (x : CallTree.Simple)
  | line (x : Line m i K n)
  | control (x : Steps.Event)
  | service (z : Listing.Label i) (data : Input m i K n z)

def Instruction.word (σ : Slate.Solver K) : Instruction m i K n → Roster.Word m i K
  | .outer x => .outer x
  | .line x => .line (x.lower σ)
  | .control e => .control e
  | .service z d => .service z (input σ n z d)

def Supported (P : Cargo Rows Cols K → Prop) (Q : Rig.Exposed Rows Cols K → Prop) :
    Roster.Word m i K → Prop
  | .line x => SafeLine P x
  | .service z u => SafeInput P Q z u
  | _ => True

theorem instruction {x : Roster.Word m i K}
    (h : Supported (Resident σ n) (Prepared σ n) x) :
    ∃ d : Instruction m i K n, d.word σ = x := by
  cases x with
  | outer x => exact ⟨.outer x,rfl⟩
  | line x =>
    obtain ⟨v,e⟩ := line_view (x:=x) h
    exact ⟨.line v,congrArg Roster.Word.line e⟩
  | control x => exact ⟨.control x,rfl⟩
  | service z u =>
    obtain ⟨v,e⟩ := input_view (x:=u) (z:=z) h
    exact ⟨.service z v,congrArg (Roster.Word.service z) e⟩

theorem all {l : List (Roster.Word m i K)}
    (h : ∀ u ∈ l, Supported (Resident σ n) (Prepared σ n) u) :
    ∃ d : List (Instruction m i K n), d.map (Instruction.word σ) = l := by
  induction l with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨v,e⟩ := instruction (h x List.mem_cons_self)
    obtain ⟨d,k⟩ := ih (fun u g => h u (List.mem_cons_of_mem _ g))
    exact ⟨v::d,congrArg₂ List.cons e k⟩

end
end FastLDMI.Saved
