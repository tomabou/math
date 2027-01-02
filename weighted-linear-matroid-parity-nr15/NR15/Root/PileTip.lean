import NR15.Root.PileAppend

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

theorem Packed.key_lift (p : i ∈ H) : key Y (r i) = key Y i := by
  by_cases y : r i = i
  · rw [y]
  exact (w.shot.label.echo _ p y).2

theorem Packed.real (p : i ∈ plus r T) (u : T ⊆ H) :
    ∃ j ∈ T, (j = i ∨ r j = i) ∧ key Y i = key Y j := by
  rcases mem_plus.mp p with y|⟨j,y,rfl⟩
  · exact ⟨_,y,.inl rfl,rfl⟩
  exact ⟨_,y,.inr rfl,w.key_lift (u y)⟩

theorem Packed.stop (p : d.1.1 = 0) : S = ∅ := by
  apply w.surface.finish
  apply eq_empty_iff_forall_notMem.mpr
  intro i y
  exact (w.deck.names.pos (mem_image_of_mem _ (more y))).ne' p

theorem Packed.tip (p : 0 < d.1.1) : ∃ i, Hall.Last K h ρ S U R V H e i := by
  obtain ⟨k,y,_⟩ := mem_image.mp (w.deck.names.last p).1
  obtain ⟨i,q,_⟩ := w.real y inter_subset_right
  have h : (V ∩ H).Nonempty := ⟨_,q⟩
  exact ⟨_,w.surface,max'_mem _ h,fun j d => le_max' _ j d⟩

variable (u : Hall.Last K h ρ S U R V H e i)
include u

theorem Packed.length : 0 < d.1.1 :=
  w.deck.names.pos (mem_image_of_mem _ (more u.head))

theorem Packed.top : key Y i = d.1.top := by
  have a := w.deck.names.last (w.length u)
  refine le_antisymm (a.2 _ (mem_image_of_mem _ (more u.head))) ?_
  obtain ⟨l,y,g⟩ := mem_image.mp a.1
  obtain ⟨j,p,_,c⟩ := w.real y inter_subset_right
  rw [← g,c]
  exact w.layout.mono _ (w.shot.panel.active (more (mem_inter.mp p).2)) _
    (w.shot.panel.active (more u.here)) (u.final _ p)

theorem Packed.sorted :
    Sorted (last d) (group (key Y) (plus r (V ∩ H)) (key Y i)) := by
  rw [w.top u]; exact w.deck.members _

theorem Packed.hit : i ∈ group (key Y) (plus r (V ∩ H)) (key Y i) :=
  in_group.mpr ⟨more u.head,rfl⟩

end NR15.Root.Pile
