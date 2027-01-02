import NR15.Root.BeginPanel

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board.Begin
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.Fieldwork
open NR53.Wedge
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {ι : I → ℕ} {χ : I → Bool} {W S U : Finset I} {K : Matrix I I F}
  {x y : I} {h : I → I} {ρ : I → ℕ} {φ : ℕ → I}
  {v : Port.View F} {B : Gate.Board} {D : Port.Factors F} {z : Carrier.Notes F}
  {R : Finset ℕ} {i j k l m n t b : ℕ} {mask : Mem Bool}
open Hall Pipe Display

variable (a : Named ι χ U v b φ)
include a
local notation "R₀" => Gate.rows (table v b)

omit a
def blank (F : Type) [Field F] : Wires.Result F :=
  let y : Wires.Code F := (0,fun _ => (0,0,0,0))
  (((y,fun _ => 0),y),(0,fun _ => false,fun _ => 0),Stack.zero,0)
def notes (D : Port.Factors F) : Carrier.Notes F :=
  ((0,fun _ => (0,blank F)),Port.base D,Port.right D)
def canvas (v : Port.View F) (b : ℕ) (D : Port.Factors F) :=
  Cargo.draw (table v b) (cards v) (notes D) Pile.empty 0 b
variable {g : ℕ → Finset I → Prop} {s : Stack}
theorem ready (bs : Carrier.Base ι χ m s (Port.base D) g) (p : Port.width D = 0) :
    Carrier.Ready ι χ m n g D (notes D) (m+l) 0 0 := by
  refine ⟨.slide .nil (Nat.le_add_right ..),Carrier.init bs,?_,?_,?_⟩
  · intro i w; omega
  · intro i w; omega
  rintro _ _ ⟨_,h,_⟩; exact (Nat.not_lt_zero _ h).elim

include a
theorem Named.snapshot :
    Snapshot ι χ (capacity v) z (role F φ) R₀ ∅ _root_.id (table v b) (cards v)
      (Port.total v) 0 := by
  refine ⟨by rw [empty_inter];exact a.panel _ _,a.labels,?_,?_,?_,le_rfl,le_rfl⟩
  · intro i
    rw [Gate.existsAt_iff,plus_self]
    refine ⟨And.left,fun w => ⟨w,?_⟩⟩
    rw [Gate.born,Gate.expiry,right w]
    exact ⟨le_rfl,a.extent⟩
  · rw [empty_inter]
    exact ⟨sdiff_subset.trans subset_union_left,by simp [Pipe.plus]⟩
  rw [plus_self]
  exact fun _ w => (row.mp w).1

theorem Named.packed (D : Port.Factors F) (e : Yard K h ∅) (d : Ranked h ρ)
    (u : U ⊆ W) :
    Pile.Packed K h ρ ∅ U W R₀ ∅ R₀ (role F φ) ι χ (capacity v) _root_.id
      (notes D) (table v b) (cards v) 0 b Pile.empty := by
  have s := a.surface e d
  have t : (∅ : Finset I) ∪ U ⊆ W := union_subset (empty_subset _) u
  have v₀ := a.snapshot (z:=notes D)
  exact ⟨⟨s,t,fun _ w => (row.mp w).1,a.layout,v₀,v₀.whole (ground s t) (plus_self _).symm⟩,
    by rw [empty_inter,plus_self];exact Pile.init,by simp [Pile.Armed]⟩

end NR15.Root.Board.Begin
