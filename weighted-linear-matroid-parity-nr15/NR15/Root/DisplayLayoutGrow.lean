import NR15.Root.DisplayLayout

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Display
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Hall Pipe
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} 
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {places : ℕ → Gate.Place} {labels : ℕ → Card F}
local notation "newB" => grow B n places
local notation "newY" => write Y (Gate.extent B) n labels

variable (v : Layout B Y t b) (c : Starts B places n t b)
    (p : ∀ i ∈ zone B n, key labels i = Gate.extent B)
include v c p

omit c p in
theorem Layout.old_key (u : i ∈ Gate.rows B) : key (newY) i = key Y i := by
  rw [key,write_before (Gate.row.mp u).1]
  rfl

omit v c in
theorem new_key (u : i ∈ zone B n) : key (newY) i = Gate.extent B := by
  rw [key,write_in (in_zone.mp u)]
  exact p _ u

theorem Layout.extend : Layout (newB) (newY) (t+n) b := by
  refine ⟨v.toClock.grow c,?_,?_⟩
  · intro i d
    rw [rows_grow,mem_union] at d
    rcases d with d|d
    · rw [v.old_key d]; exact v.small _ d
    rw [new_key p d]; exact (in_zone.mp d).1
  intro i d j y h
  rw [rows_grow,mem_union] at d y
  rcases d with d|d <;> rcases y with y|y
  · rw [v.old_key d,v.old_key y]; exact v.mono _ d _ y h
  · rw [v.old_key d,new_key p y]; exact (v.small _ d).trans (Gate.row.mp d).1.le
  · exact ((Gate.row.mp y).1.not_ge ((in_zone.mp d).1.trans h)).elim
  rw [new_key p d,new_key p y]

end NR15.Root.Display
