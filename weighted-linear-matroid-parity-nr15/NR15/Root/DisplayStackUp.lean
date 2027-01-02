import NR15.Root.DisplayAdded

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

variable {e' : ℕ → Role I F} {q : Section I F}
  {p : ℕ → Gate.Place} {a₀ : ℕ → Card F}
variable (w : Shelf K h ρ S U W R V H e ι χ m r z B Y t b)
    (v : Added K h ρ ι χ m z z' B Y t b n e e' r g q J p a₀)
    (u : Fits K h S U W V e (Section.axes q))
include w v

include u

theorem Shelf.append : Shelf K h ρ (S ∪ q.axes) U W (R ∪ J) (V ∪ J) (H ∪ J)
    e' ι χ m g z' (grow B n p) (write Y (Gate.extent B) n a₀) (t+n) b := by
  have a := w.spike v u
  have c := w.surface.cast (e':=e') (fun _ d => v.agree _ (w.size _ d))
  have f := c.extend a
  have d : (S ∪ q.axes) ∪ U ⊆ W := union_subset
    (union_subset (subset_union_left.trans w.ready) u.size) (subset_union_right.trans w.ready)
  have h := w.layout.merged v.start v.key (w.fresh v) v.credit v.all v.panel
    (fun _ z _ n => a.ne (c.exposed.sub z) n) v.label
  refine ⟨f,d,?_,w.layout.extend v.start v.key,h,
    (w.extended v).coherent w.table h (ground f d) ?_⟩
  · intro i p
    rcases mem_union.mp p with k|k
    · exact (w.size _ k).trans_le (Nat.le_add_right _ _)
    exact (in_zone.mp (v.all.subset (more k))).2
  intro i y g
  rw [cols_grow w.layout.short,mem_union] at y
  exact Pipe.mono (subset_inter subset_union_right subset_union_right)
    (v.all.symm.subset (y.resolve_left g))

variable {s q : Stack} {paint : Mem Bool} {D₁ : List I}

variable (w₁ : ArmLine h ρ S x D₁ ι χ m s paint)
include w₁
local notation "cur" => Gate.extent B
local notation "newE" => pinAt e S x D₁ (cur)
local notation "newR" => retag r _root_.id (cur)
local notation "pins" => pinPlace (cur) t b s (ι x) paint
local notation "pinY" => pinCard F (cur) s (ι x)
local notation "newB" => grow B (Prod.fst s) (pins)
local notation "newY" => write Y (cur) (Prod.fst s) (pinY)
local notation "lane" => zone B (Prod.fst s)

omit w v u in
theorem ArmLine.added (a : Gate.sources B ≤ Gate.extent B) (b₀ : t+s.1 < b) :
    Added K h ρ ι χ m z z B Y t b s.1 e (newE) r (newR) (.second S x)
      (lane) (pins) (pinY) :=
  ⟨w₁.start b₀,fun _ _ => rfl,.refl,fun _ d => pin_earlier d,fun _ d => retag_old d,
    w₁.zone,w₁.valid,w₁.panel a,w₁.label⟩

end NR15.Root.Display
