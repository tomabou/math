import NR15.Root.DisplayFirstLen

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

variable {s q : Stack} {paint : Mem Bool} {D₁ : List I}

variable {wire : Wires.Flagged F} {owner : Mem ℕ} {control : Mem F} {P₀ : Port.Factors F}
open NR15.Flag.Ordered.TF (emitted)

variable (w : FirstLine K h ρ S x f L ι χ m s wire owner control)
include w
local notation "cur" => Gate.extent B
local notation "len" => Wires.len (Prod.fst wire)
local notation "I₀" => zone B (len)
local notation "count" => width (len) (χ x)
local notation "lane" => zone B (count)
local notation "newE" => stamp e S x f L (cur)
local notation "newR" => retag r (proxy (cur) (len) (χ x)) (cur)
local notation "pins" => firstPlace (cur) t b m (ι x) (χ x) wire
local notation "marks" => firstCard (cur) s (χ x) wire owner control
local notation "newB" => grow B (count) (pins)
local notation "newY" => write Y (cur) (count) (marks)

theorem FirstLine.place (d : i ∈ (I₀)) :
    (newB).2.2 i =
      Gate.place (m+i,Wires.palette wire.1 (slotIndex (cur) (len) i))
        (if χ x then m+((cur)+(len)) else ι x,false) i (wall t (cur) (len) i) b := by
  rw [grow_new (w.in_lane d),firstPlace]
  exact ite_eq_left (in_zone.mp d).2

theorem FirstLine.relay (d : χ x = true) :
    (newB).2.2 ((cur)+(len)) =
      Gate.place (m+((cur)+(len)),true) (ι x,true) ((cur)+(len)) (t+(len)+1) b := by
  rw [grow_new (w.at_last d),firstPlace]
  exact ite_eq_right (lt_irrefl _)

theorem FirstLine.family (d : i ∈ (lane)) :
    Gate.family (newB) i = i := by
  rw [Gate.family,grow_new d,firstPlace]
  split <;> rfl

theorem FirstLine.key (d : i ∈ (lane)) : Display.key (marks) i = (cur) := by
  rw [Display.key,firstCard]; split <;> rfl

theorem FirstLine.start (p : t+(count) < b) : Starts B (pins) (count) t b := by
  refine ⟨p,?_,?_,?_⟩
  · intro i d
    rw [← grow_new (places:=pins) d]
    rcases w.split d with u|⟨a,rfl⟩
    · rw [w.place u]
      have q := wall_low (t:=t) u
      exact ⟨q.1,q.2.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩
    rw [w.relay a,width,ite_eq_left a]
    change t < t+(len)+1 ∧ t+(len)+1 ≤ t+((len)+1)
    omega
  · intro i d
    rw [firstPlace];split <;> rfl
  intro i d
  have g := w.family (t:=t) (b:=b) d
  rw [Gate.family,grow_new d] at g
  rw [g]; exact ⟨(in_zone.mp d).1,le_rfl⟩

end NR15.Root.Display
