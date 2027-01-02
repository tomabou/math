import NR15.Root.DisplayPush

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
variable {α β : Bool}  {p q Z : ℕ}

variable {Y Y' : Cards F} {τ : Gate.Tape} {ends : Bool → I} {mask : Mem Bool}

variable {B' : Gate.Board} {Y₀ : Cards F} {z₀ : Notes F}

variable {places : ℕ → Gate.Place} {labels : ℕ → Card F}
local notation "newB" => grow B n places
local notation "newY" => write Y (Gate.extent B) n labels

structure Clock (B : Gate.Board) (t b : ℕ) : Prop where
  short : Gate.sources B ≤ Gate.extent B
  valid : t < b
  born : ∀ i ∈ Gate.rows B, Gate.born B i ≤ t
  stop : ∀ i ∈ Gate.rows B, t < Gate.expiry B i → Gate.expiry B i = b
  family : ∀ i ∈ Gate.cols B, Gate.family B i ≤ i

structure Starts (B : Gate.Board) (places : ℕ → Gate.Place) (n t b : ℕ) : Prop where
  valid : t+n < b
  born : ∀ i ∈ zone B n, t < (places i).2.2.1 ∧ (places i).2.2.1 ≤ t+n
  stop : ∀ i ∈ zone B n, (places i).2.2.2 = b
  family : ∀ i ∈ zone B n, Gate.extent B ≤ (places i).2.1 ∧ (places i).2.1 ≤ i

variable (v : Clock B t b)
include v
theorem Clock.delay (g : t ≤ a) (h : a < b) :
    Gate.existsAt B i a = Gate.existsAt B i t := by
  rw [Bool.eq_iff_iff,Gate.existsAt_iff,Gate.existsAt_iff]
  constructor
  · exact fun y => ⟨y.1,v.born i y.1,g.trans_lt y.2.2⟩
  exact fun y => ⟨y.1,y.2.1.trans g,(v.stop i y.1 y.2.2).symm ▸ h⟩

variable (c : Starts B places n t b)
include c

theorem Clock.grow : Clock (newB) (t+n) b := by
  have y := cols_grow (places:=places) (n:=n) v.short
  refine ⟨v.short.trans (Nat.le_add_right _ _),c.valid,?_,?_,?_⟩
  · intro i d
    rw [rows_grow,mem_union] at d
    rw [Gate.born]
    rcases d with u|u
    · rw [grow_old u]; exact (v.born i u).trans (Nat.le_add_right _ _)
    rw [grow_new u]; exact (c.born _ u).2
  · intro i d
    rw [rows_grow,mem_union] at d
    rw [Gate.expiry]
    rcases d with u|u
    · rw [grow_old u]; exact fun g => v.stop i u ((Nat.le_add_right _ _).trans_lt g)
    rw [grow_new u]; exact fun _ => c.stop _ u
  intro i d
  rw [y,mem_union] at d
  rw [Gate.family]
  rcases d with u|u
  · rw [grow_old (Gate.sub _ u)]; exact v.family _ u
  rw [grow_new u]; exact (c.family _ u).2

end NR15.Root.Display
