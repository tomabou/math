import NR15.Root.DisplayArmLine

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

variable (w : ArmLine h ρ S x D₁ ι χ m s paint)
include w
local notation "cur" => Gate.extent B
local notation "newE" => pinAt e S x D₁ (cur)
local notation "newR" => retag r _root_.id (cur)
local notation "pins" => pinPlace (cur) t b s (ι x) paint
local notation "pinY" => pinCard F (cur) s (ι x)
local notation "newB" => grow B (Prod.fst s) (pins)
local notation "newY" => write Y (cur) (Prod.fst s) (pinY)
local notation "lane" => zone B (Prod.fst s)

local notation "inLane" => (newB)

theorem ArmLine.zone : plus (newR) (lane) = (lane) := by
  ext i; rw [mem_plus]
  refine ⟨fun x => x.elim _root_.id ?_,Or.inl⟩
  rintro ⟨j,d,rfl⟩
  rw [w.at_new d]; exact d

theorem ArmLine.label : Labels ι χ m (newE) (lane) (newR) (newB) (newY) := by
  let K : Matrix I I F := 0
  have a (i : ℕ) (d : i ∈ (lane)) : (newY) i = (pinY) i := write_in (in_zone.mp d)
  refine ⟨?_,?_,fun _ u n => (n (w.at_new u)).elim,?_,?_,?_,?_,?_⟩
  · intro i d
    obtain ⟨y,p,n,r,g⟩ := w.forms (e:=e) d
    rw [kind,a _ d,r]; rfl
  · intro i d
    rw [reprAt,a _ d,w.at_new d]; rfl
  · intro i d j v
    rw [key,key,a _ d,a _ v,(w.valid (e:=e) (K:=K)).area d,
      (w.valid (e:=e) (K:=K)).area v]
    exact iff_of_true rfl rfl

  · intro i d
    obtain ⟨y,p,n,r,g⟩ := w.forms (e:=e) d
    rw [Hall.chosen,weight,r,inkAt,a _ d,pinCard,g]
    change Ledger.Patch ι {x,y} (axis F y) (leafStore F (ι y) (ι x)) _
    rw [leaf_eq]
    exact Ledger.second (fun q => n (w.distinct p w.arms.star.mem q.symm))
      (Nat.sub_pos_of_lt w.room)
  · intro i d b
    obtain ⟨y,p,n,r,g⟩ := w.forms (e:=e) d
    rw [r] at b; cases b
  · intro i d T l k a
    obtain ⟨y,p,n,r,g⟩ := w.forms (e:=e) d
    rw [r] at a; cases a
    rw [Gate.incoming,Gate.ink,grow_new d]
    exact ⟨rfl,w.color _ w.arms.star.mem⟩
  intro i d a
  obtain ⟨y,p,n,r,g⟩ := w.forms (e:=e) d
  rw [r] at a;cases a

end NR15.Root.Display
