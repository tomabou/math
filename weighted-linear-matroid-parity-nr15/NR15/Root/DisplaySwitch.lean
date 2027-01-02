import NR15.Root.DisplayArea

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
  {x y : I} {f : I → F} {h : I → I} {ρ : I → ℕ} {u : Flag.Note I F}
  {L N : Flag.Sequence I F} {A : Wires.Result F} {e : ℕ → Role I F}
  {B C : Gate.Board} {D : Port.Factors F} {z z' : Carrier.Notes F}
  {R V T H J E P : Finset ℕ} {i j k l m n a t b : ℕ} {r g : ℕ → ℕ}
open Carrier
variable {α β : Bool}  {p q Z : ℕ}

variable {Y : Cards F} {s : Stack} {G : Lamps} {X₀ : Rotor F}

variable {M : Matrix I I F} {h' δ : I → I} {A₀ T₀ Z₀ : Finset I}
  {ends : Bool → I}

variable (w : Force K M h h' ρ δ S U T₀ Z₀ R V e ends P H ι χ m z r B Y G l t n s)
include w
local notation "motor" => rotor B Y G l t n (tags Y s)
local notation "rest" => survivors T₀ e P R V ∩ H
local notation "keepV" => retained T₀ e P V ∩ H
local notation "cur" => current h' T₀ e P

theorem Force.same (a : i ∈ (rest)) (f : Free e P i) :
    Gate.incoming (steer motor) i = Gate.incoming B i ∧
    Gate.ink (steer motor) i = Gate.ink B i ∧
    inkAt (record motor) i = inkAt Y i := by
  have b := no_change (w.here a)
    (fun d => (mem_rewired.mp ((w.turn (mem_inter.mp a).2).mp d)).2 f)
  exact ⟨b.1,b.2.1,congrArg Prod.snd (congrArg Prod.snd b.2.2)⟩

theorem Force.switched (a : i ∈ (rest)) (f : ¬Free e P i) :
    Gate.incoming (steer motor) i = ι (h' (out e i)) ∧
    Gate.ink (steer motor) i = χ (h' (out e i)) ∧
    inkAt (record motor) i = Ledger.leaf F (ι (out e i)) (ι (h' (out e i))) := by
  obtain ⟨d,u⟩ := (w.alternative a).resolve_left f
  have z := changed (w.here a) ((w.turn (mem_inter.mp a).2).mpr
    (mem_rewired.mpr ⟨d,f⟩))
  have y : headAt motor i = ι (h' (out e i)) := by
    unfold headAt
    rw [w.pin (mem_inter.mp a).2 u]
    exact (w.move i d u).1
  rw [y,w.pin (mem_inter.mp a).2 u] at z
  exact ⟨z.1,z.2.1.trans (w.move i d u).2,z.2.2⟩

theorem Force.patch (a : i ∈ (rest)) :
    Ledger.Patch ι (Hall.chosen cur i) (weight cur i)
      (inkAt (record motor) i) (m-1) := by
  by_cases f : Free e P i
  · rw [Hall.chosen,weight,current_free f,(w.same a f).2.2]
    exact w.label.ink _ (mem_inter.mp a).2
  obtain ⟨p,d⟩ := (w.alternative a).resolve_left f
  obtain ⟨_,c,r,b,_⟩ := w.star p d
  have h := w.stock (mem_retained.mp p).1 ((b.2 _).mpr b.1)
  have s : ι (h' (out e i)) ≠ ι (out e i) := fun t => r (w.faithful c h t.symm)
  rw [Hall.chosen,weight,w.swap_star p d,(w.switched a f).2.2]
  exact Ledger.second s (Nat.sub_pos_of_lt w.room)

theorem Force.arm_next (a : i ∈ (rest)) (b : cur i = .second A₀ x y) :
    Gate.incoming (steer motor) i = ι x ∧ Gate.ink (steer motor) i = χ x := by
  by_cases f : Free e P i
  · rw [(w.same a f).1,(w.same a f).2.1]
    rw [current_free f] at b
    exact w.label.second _ (mem_inter.mp a).2 _ _ _ b
  obtain ⟨p,d⟩ := (w.alternative a).resolve_left f
  rw [w.swap_star p d] at b
  cases b
  exact ⟨(w.switched a f).1,(w.switched a f).2.1⟩

end NR15.Root.Display
