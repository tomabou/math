import NR15.Root.DisplayStackUp
import NR15.Root.HallDrop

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

variable {s : Stack} (w : Shelf K h ρ S U W R V H e ι χ m r z B Y t b)
  (x₀ : i ∈ V ∩ H)
  (x₁ : ∀ j ∈ V ∩ H, j ≤ i)
  (x₂ : Display.Cut H V (Hall.below e (Role.area (e i)) H) r s)
include w x₀ x₁ x₂
local notation "past" => retire B s t
local notation "top" => Role.area (e i)
local notation "r₁" => Hall.below e (top) R
local notation "v₁" => Hall.below e (top) V
local notation "h₁" => Hall.below e (top) H

theorem Shelf.drop (p : t+1 < b) :
    Shelf K h ρ (S \ (top)) U W (r₁) (v₁) (h₁) e ι χ m r z past Y (t+1) b := by
  have a := w.layout.pop w.shot x₂
  have y : (v₁) ∩ (h₁) = V ∩ (h₁) := by
    ext j; simp only [in_below,mem_inter]; tauto
  have k := w.layout.drop w.shot x₂ p
  refine ⟨(Hall.Last.remaining ⟨w.surface,x₀,x₁⟩),
    (union_subset_union sdiff_subset (Subset.refl _)).trans w.ready,
    fun _ d => w.size _ (in_below.mp d).1,w.layout.retired p,?_,?_⟩
  · exact ⟨by rw [y]; exact k.panel,k.label,k.focus,by rw [y];exact k.window,k.size,k.short,k.units⟩
  intro z₀ u D d
  exact a.firm (w.table u d) (fun _ x y => (y x).elim) (fun _ x y => (y x).elim)

end NR15.Root.Display
