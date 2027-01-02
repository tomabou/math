import NR15.Root.DisplayFirstLine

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

theorem FirstLine.base : 0 < (len) := w.feeds.size.trans_gt w.live
theorem FirstLine.in_lane (d : i ∈ (I₀)) : i ∈ (lane) := by
  obtain ⟨p,q⟩ := in_zone.mp d
  exact in_zone.mpr ⟨p,q.trans_le (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem FirstLine.split (d : i ∈ (lane)) : i ∈ (I₀) ∨ χ x = true ∧ i = (cur)+(len) := by
  rw [in_zone,width] at d
  rw [in_zone]
  by_cases c : χ x = true <;> simp [c] at d ⊢ <;> omega

theorem FirstLine.at_new (d : i ∈ (I₀)) :
    (newR) i = if χ x then (cur)+(len) else i := retag_new (in_zone.mp d).1

theorem FirstLine.proxy (d : i ∈ (I₀)) (u : (newR) i ≠ i) :
    χ x = true ∧ (newR) i = (cur)+(len) := by
  rw [w.at_new d] at u ⊢
  by_cases c : χ x = true <;> simp [c] at u ⊢

theorem FirstLine.at_last (g : χ x = true) : (cur)+(len) ∈ (lane) := by
  rw [in_zone,width,ite_eq_left g]; omega

theorem FirstLine.fill : plus (newR) (I₀) = (lane) := by
  ext i
  rw [mem_plus]
  constructor
  · rintro (a|⟨j,a,rfl⟩)
    · exact w.in_lane a
    rw [w.at_new a]; split
    · exact w.at_last ‹_›
    exact w.in_lane a
  intro d
  rcases w.split d with a|⟨c,rfl⟩
  · exact .inl a
  have t : (cur) ∈ (I₀) := in_zone.mpr ⟨le_rfl,Nat.lt_add_of_pos_right w.base⟩
  exact .inr ⟨_,t,by rw [w.at_new t,ite_eq_left c]⟩

theorem FirstLine.index (d : i ∈ (I₀)) :
    slotIndex (cur) (len) i < L.length := (slot_lt d).trans_eq w.feeds.size

theorem FirstLine.forms (d : i ∈ (I₀)) :
    ∃ M N, (newE) i = .first S x f M (L[slotIndex (cur) (len) i]'(w.index d)) N := by
  rw [zone,w.feeds.size] at d
  rw [stamp_at d]
  simp only [w.feeds.size]
  exact ⟨_,_,rfl⟩

end NR15.Root.Display
