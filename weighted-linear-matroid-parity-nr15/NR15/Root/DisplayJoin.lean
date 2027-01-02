import NR15.Root.DisplayWindowGrow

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

theorem plus_union :
    plus r (H ∪ J) = plus r H ∪ plus r J := by
  unfold Pipe.plus; rw [image_union]; ext i; simp only [mem_union]; tauto

/-- A complete group is placed after the current window. -/
structure Join (ι : I → ℕ) (χ : I → Bool) (m : ℕ) (z : Notes F)
    (e : ℕ → Role I F) (H V J : Finset ℕ) (r : ℕ → ℕ) (B : Gate.Board) : Prop where
  left : Panel ι χ m z e H V r B
  right : Panel ι χ m z e J J r B
  sep : ∀ i ∈ plus r H, ∀ j ∈ plus r J, i < j
  fresh : ∀ i ∈ plus r V, ∀ j ∈ plus r J, Gate.family B i ≠ Gate.family B j
  apart : ∀ i ∈ H, ∀ j ∈ J, (e i).area ≠ (e j).area
  see : ∀ i ∈ H, ∀ j ∈ J, Gate.gate B j (r i) = true

variable (w : Join ι χ m z e H V J r B)
include w

theorem Join.lt (a : i ∈ H) (b : j ∈ J) : i < j := w.sep _ (more a) _ (more b)

theorem Join.ne (a : i ∈ H) (b : j ∈ J) : r i ≠ r j := (w.sep _ (lift a) _ (lift b)).ne

theorem Join.places : Places (H ∪ J) (V ∪ J) r := by
  refine ⟨union_subset_union w.left.sub (Subset.refl _),?_,?_,?_,?_⟩
  · intro i h
    exact (mem_union.mp h).elim (w.left.late _) (w.right.late _)
  · intro i h d y
    rcases mem_union.mp h with a|a <;> rcases mem_union.mp y with b|b
    · exact w.left.free _ a d b
    · exact (w.sep _ (lift a) _ (more b)).false
    · exact (w.sep _ (more b) _ (lift a)).false
    exact w.right.free _ a d b
  · intro i h d
    rcases mem_union.mp h with a|a
    · exact mem_union_left _ (w.left.transit _ a d)
    exact mem_union_right _ a
  intro i h j g b q
  rcases mem_union.mp h with u|u <;> rcases mem_union.mp g with v|v
  · exact w.left.gap i u j v b q
  · exact ((w.sep _ (lift u) _ (more v)).not_ge q).elim
  · exact ((w.lt v u).not_ge b.le).elim
  exact w.right.gap _ u _ v b q

end NR15.Root.Display
