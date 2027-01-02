import NR15.Root.DisplayArmPanel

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

structure Shelf (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (S U W : Finset I)
    (R V H : Finset ℕ) (e : ℕ → Role I F) (ι : I → ℕ) (χ : I → Bool) (m : ℕ)
    (r : ℕ → ℕ) (z : Notes F) (B : Gate.Board) (Y : Cards F) (t b : ℕ) : Prop where
  surface : Surface K h ρ S U R V H e
  ready : S ∪ U ⊆ W
  size : ∀ i ∈ R, i < Gate.extent B
  layout : Layout B Y t b
  shot : Snapshot ι χ m z e H V r B Y (Gate.extent B) t
  table : Coherent K W ι χ m z B

structure Fits (K : Matrix I I F) (h : I → I) (S U W : Finset I) (V : Finset ℕ)
    (e : ℕ → Role I F) (Q : Finset I) : Prop where
  yard : Yard K h (S ∪ Q)
  free : Disjoint (S ∪ Q) U
  off : Disjoint S Q
  size : Q ⊆ W
  wall : ∀ i ∈ V, ∀ x, Unseen (domain e i) (weight e i) x →
    ∀ l ∈ Q, (K *ᵥ x) l = 0

structure Added (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (m : ℕ) (z z' : Notes F) (B : Gate.Board) (Y : Cards F) (t b n : ℕ)
    (e e' : ℕ → Role I F) (r g : ℕ → ℕ) (q : Section I F) (J : Finset ℕ)
    (p : ℕ → Gate.Place) (a : ℕ → Card F) : Prop where
  start : Starts B p n t b
  key : ∀ i ∈ zone B n, Display.key a i = Gate.extent B
  credit : Credit z z' (m+Gate.extent B)
  agree : ∀ i < Gate.extent B, e' i = e i
  repr : ∀ i < Gate.extent B, g i = r i
  all : plus g J = zone B n
  pack : Pack K h ρ q J e'
  panel : Panel ι χ m z' e' J J g (grow B n p)
  label : Labels ι χ m e' J g (grow B n p) (write Y (Gate.extent B) n a)

theorem ground (s : Surface K h ρ S U R V H e) (q : S ∪ U ⊆ W) :
    Ground W e H (V ∩ H) := by
  refine ⟨?_,fun _ d => (s.bounded _ (mem_inter.mp d).1).trans (subset_union_left.trans q)⟩
  intro i d
  have p := s.exposed.sub d
  have y := s.atPin p
  by_cases t : i ∈ V
  · exact q (mem_union_left _ (s.bounded _ t y))
  exact q (mem_union_right _ (s.source_area (mem_sdiff.mpr ⟨p,t⟩) y))

end NR15.Root.Display
