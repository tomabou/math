import NR15.Root.PileBelow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Pile
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Display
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

variable {d : Deck} {Q : Finset I} {a₁ : I}

variable (w : Packed K h ρ S U W R V H e ι χ m r z B Y t b d)
include w

variable (u : Hall.Last K h ρ S U R V H e i)
include u
local notation "top" => Role.area (e i)
local notation "r₁" => Hall.below e (top) R
local notation "v₁" => Hall.below e (top) V
local notation "h₁" => Hall.below e (top) H
local notation "old" => retire B (last d) t

theorem Packed.drop (p : t+1 < b) :
    Packed K h ρ (S \ (top)) U W (r₁) (v₁) (h₁) e ι χ m r z old Y (t+1) b (pop d) := by
  refine ⟨w.toShelf.drop u.head u.final (w.cut u) p,?_,?_⟩
  · have y : (v₁) ∩ (h₁) = Hall.below e (top) (V ∩ H) := by
      ext j; simp only [in_below,mem_inter]; tauto
    rw [y,w.shrunk u inter_subset_right,(w.sorted u).list.1,w.top u]
    exact w.deck.pop (w.length u)
  intro j a c
  exact in_below.mpr ⟨w.armed _ (in_below.mp a).1 c,(in_below.mp a).2⟩

theorem Packed.span : Span B Y z (old) Y z t m :=
  w.layout.pop w.shot (w.cut u)

theorem Packed.first_pos : 0 < (last d).1 :=
  w.deck.last_pos (w.length u)

theorem Packed.front :
    (last d).2 0 ∈ V ∩ H ∧ (e ((last d).2 0)).area = (top) := by
  obtain ⟨a,b⟩ := (w.sorted u).first (w.first_pos u)
  obtain ⟨p,q⟩ := in_group.mp a
  obtain ⟨k,f,y,g⟩ := w.real p inter_subset_right
  have z : k = (last d).2 0 := by
    rcases y with y|y
    · exact y
    have h := b k (in_group.mpr ⟨more f,g.symm.trans q⟩)
    exact le_antisymm ((w.shot.panel.late _ (mem_inter.mp f).2).trans_eq y) h
  rw [←z]
  exact ⟨f,(w.shot.label.group _ (mem_inter.mp f).2 _ u.here).mp (g.symm.trans q)⟩

end NR15.Root.Pile
