import NR15.Root.DisplayLabelsNext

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

theorem Force.member (d : i ∈ plus r (keepV)) :
    i ∈ Gate.rows (steer motor) := by
  rw [w.rows]; exact mono w.trim.sub d

theorem Force.copies (d : i ∈ plus r (keepV)) (u : j ∈ plus r (keepV)) (q : i ≠ j)
    (v : Gate.family (steer motor) i = Gate.family (steer motor) j) :
    i ∈ (keepV) ∧ j ∈ (keepV) ∧ (cur i).tier ≠ true ∧ (cur i).area = (cur j).area ∧
    Gate.incoming (steer motor) i = Gate.incoming (steer motor) j ∧
    Gate.ink (steer motor) i = Gate.ink (steer motor) j := by
  rw [(route_names (w.member d)).2.2.1,(route_names (w.member u)).2.2.1] at v
  obtain ⟨a,b,c,h,_⟩ := w.trim.copies _ d _ u q v
  have e := (w.trim.copies _ u _ d (Ne.symm q) v.symm).2.2.1
  have ai := w.trim.sub a
  have bj := w.trim.sub b
  have p := (mem_inter.mp a).1
  have t := (mem_inter.mp b).1
  have z := w.kept t
  rw [reserve,← h] at z
  have m := ((w.star p c).2.2.2.1.2 _).mp z
  have x := w.arm_next ai (w.swap_star p c)
  have y := w.arm_next bj (w.swap_star t e)
  exact ⟨a,b,by rw [w.tier ai]; exact c,(w.area ai bj).mpr h,
    by rw [x.1,y.1,m],by rw [x.2,y.2,m]⟩

theorem Force.consistent (d : i ∈ plus r (keepV)) (u : j ∈ plus r (keepV))
    (v : Gate.family (steer motor) i = Gate.family (steer motor) j) :
    Gate.ink (steer motor) i = Gate.ink (steer motor) j ∧
    (i ∈ rewired T₀ e P V ↔ j ∈ rewired T₀ e P V) := by
  by_cases h : i = j
  · simp [h]
  obtain ⟨a,b,_,f,_,y⟩ := w.copies d u h v
  have x := (w.area (w.trim.sub a) (w.trim.sub b)).mp f
  rw [mem_rewired,mem_rewired,and_iff_right (mem_inter.mp a).1,and_iff_right (mem_inter.mp b).1]
  exact ⟨y,not_congr ⟨fun c => c.keep x,fun c => c.keep x.symm⟩⟩

end NR15.Root.Display
