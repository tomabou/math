import NR15.Root.DisplayArmMarks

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

theorem ArmLine.panel (q : Gate.sources B ≤ Gate.extent B) :
    Panel ι χ m z (newE) (lane) (lane) (newR) (newB) := by
  have a := w.valid (K:=(0 : Matrix I I F)) (e:=e) (B:=B)
  have y : Places (lane) (lane) (newR) := by
    refine ⟨Subset.refl _,fun _ d => (w.at_new d).ge,fun _ d n => (n (w.at_new d)).elim,
      fun _ d _ => d,?_⟩
    intro i d j p l u; rw [w.at_new d] at u; exact (l.not_ge u).elim
  have k : Keys (lane) (lane) (newE) (newR) (Gate.family (newB)) := by
    refine ⟨fun _ d n => (n (w.at_new d)).elim,?_,?_⟩
    · intro i d j p l
      rw [w.at_new d,w.at_new p]; exact fun q => (l q).elim
    intro i d j p _ _
    rw [Gate.family,Gate.family,grow_new (mem_inter.mp d).1,grow_new (mem_inter.mp p).1]
    rfl
  refine ⟨y,?_,?_,?_,?_,fun _ d n => (n (w.at_new d)).elim,?_,
    fun _ d n => (n (w.at_new d)).elim,k,?_,?_,?_,fun _ d n => (n (w.at_new d)).elim,?_⟩
  · rw [w.zone,rows_grow]; exact subset_union_right
  · intro i d
    exact iff_of_true (q.trans (in_zone.mp d).1) d

  · intro i d
    obtain ⟨y,p,n,r,g⟩ := w.forms (e:=e) d
    rw [w.at_new d,Gate.outgoing,grow_new d,out,r]; exact g
  · intro i d
    obtain ⟨y,p,n,r,g⟩ := w.forms (e:=e) d
    rw [w.at_new d,Gate.hue,grow_new d,out,r]
    exact (congrArg paint g).trans (w.color _ p)
  · intro i d
    obtain ⟨y,p,n,u,g⟩ := w.forms (e:=e) d
    rw [incoming,u,Gate.incoming,Gate.ink,grow_new d]
    change Input ι χ z S (axis F x) (ι x) (paint (ι x))
    rw [w.color _ w.arms.star.mem]
    exact .unit w.arms.star.mem
  · intro i d j p l u
    rw [w.zone] at d p
    rw [Gate.incoming,Gate.incoming,Gate.ink,Gate.ink,grow_new d,grow_new p]
    obtain ⟨y,b,n,r,g⟩ := w.forms (e:=e) d
    exact ⟨d,p,by simp [r,Role.tier],(a.area d).trans (a.area p).symm,rfl,rfl⟩
  · intro i d j p _ n
    exact (n ((a.area d).trans (a.area p).symm)).elim
  · intro i d j p _
    rw [w.at_new d]; exact w.hide d p
  intro i d j p _ k u
  rw [w.at_new u,w.hide u d,w.hide u p]

end NR15.Root.Display
