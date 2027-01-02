import NR15.Root.PileArms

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

variable {e' : ℕ → Role I F} {q : Section I F}
  {p : ℕ → Gate.Place} {a₀ : ℕ → Display.Card F}
variable (v : Added K h ρ ι χ m z z' B Y t b n e e' r g q J p a₀)
    (u : Fits K h S U W V e (Section.axes q))
include v u
local notation "cur" => Gate.extent B
local notation "newY" => write Y (cur) n a₀
local notation "newB" => grow B n p

theorem Packed.extend :
    Packed K h ρ (S ∪ q.axes) U W (R ∪ J) (V ∪ J) (H ∪ J) e' ι χ m g z'
      (newB) (newY) (t+n) b (append d (cur) n (newY)) := by
  have h := w.toShelf.append v u
  refine ⟨h,?_,?_⟩
  · have f : plus g ((V ∪ J) ∩ (H ∪ J)) = plus r (V ∩ H) ∪ zone B n := by
      rw [show (V ∪ J) ∩ (H ∪ J) = (V ∩ H) ∪ J by ext; simp only [mem_inter,mem_union];tauto,
        plus_union,v.all,plus_eq (R:=V ∩ H) (r:=r) (fun _ d => v.repr _ (w.size _
          (w.surface.sub (mem_inter.mp d).1)))]
    have c : plus r (V ∩ H) ⊆ Gate.rows B :=
      (Pipe.mono inter_subset_right).trans w.shot.panel.active
    rw [f]
    refine (w.deck.rename (fun i y => w.layout.old_key (c y))).pushed h.layout ?_
      (fun i y => (Gate.row.mp (c y)).1) rfl
    rw [←f]
    exact (Pipe.mono inter_subset_right).trans h.shot.panel.active
  intro i a k
  rcases mem_union.mp a with y|y
  · rw [v.agree _ (w.size _ (w.surface.sub y))] at k
    exact mem_union_left _ (w.armed _ y k)
  exact mem_union_right _ y

end NR15.Root.Pile
