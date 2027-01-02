import NR15.Root.PileDrop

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

variable (z₁ : e ((last d).2 0) = .second Q x y)
include z₁

theorem Packed.region : Q = (top) := by
  have e := (w.front u).2
  rw [z₁] at e
  exact e

theorem Packed.single : UnitStar h x Q := by
  have g := u.valid _ (mem_inter.mp (w.front u).1).1
  rw [z₁] at g
  exact g.1

theorem Packed.second_mem : j ∈ support (last d) ↔
    j ∈ V ∩ H ∧ e j = .second Q x (out e j) := by
  rw [w.support_iff u]
  constructor
  · rintro ⟨p,c⟩
    obtain ⟨k,f,b,a⟩ := w.real p inter_subset_right
    obtain ⟨v,q⟩ := mem_inter.mp f
    have y := (w.shot.label.group _ q _ u.here).mp (a.symm.trans c)
    obtain ⟨o,t⟩ := second_of_equal (u.raw u.bound) (mem_inter.mp (w.front u).1).1 v z₁
      ((w.front u).2.trans y.symm)
    have h : k = j := by
      rcases b with b|b
      · exact b
      by_cases g : r k = k
      · exact g.symm.trans b
      have y₀ := (w.shot.panel.keys.fresh _ q g).2
      rw [t] at y₀
      contradiction
    rw [←h]
    exact ⟨f,by rw [out,t];rfl⟩
  rintro ⟨f,t⟩
  exact ⟨more f,(w.shot.label.group _ (mem_inter.mp f).2 _ u.here).mpr
    (by rw [t,Role.area]; exact w.region u z₁)⟩

theorem Packed.outgoing (c : j ∈ support (last d)) :
    Gate.outgoing B j = ι (out e j) := by
  obtain ⟨a,g⟩ := (w.second_mem u z₁).mp c
  have v := (mem_inter.mp a).2
  by_cases b : r j = j
  · exact by simpa only [b] using w.shot.panel.out _ v
  have p := (w.shot.panel.keys.fresh _ v b).2
  rw [g] at p
  contradiction

theorem Packed.arms : (support (last d)).image (out e) = Q.erase x := by
  ext l
  rw [mem_image,mem_erase]
  constructor
  · rintro ⟨j,p,rfl⟩
    obtain ⟨a,g⟩ := (w.second_mem u z₁).mp p
    have y := u.valid _ (mem_inter.mp a).1
    rw [g] at y
    exact y.2.symm
  rintro ⟨p,v⟩
  obtain ⟨j,a,g,_⟩ := u.second _ (mem_inter.mp (w.front u).1).1 _ _ _ z₁ _ v p
  have h := w.armed j a (by rw [g];exact Bool.false_ne_true)
  exact ⟨_,(w.second_mem u z₁).mpr ⟨mem_inter.mpr ⟨a,h⟩,by rw [out,g];rfl⟩,
    by rw [out,g];rfl⟩

end NR15.Root.Pile
