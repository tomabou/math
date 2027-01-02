import NR15.Root.DisplaySwitch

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

theorem Force.label_next :
    Labels ι χ m cur (rest) r (steer motor) (record motor) := by
  refine ⟨?_,?_,?_,?_,fun i d => w.patch d,?_,fun i d _ _ _ => w.arm_next d,?_⟩
  · intro i d
    rw [(route_tag (w.here d)).1,w.code d]
    exact w.label.tag _ (mem_inter.mp d).2
  · intro i d
    exact (route_tag (w.here d)).2.2.1.trans (w.label.link _ (mem_inter.mp d).2)
  · intro i d n
    rw [(route_tag (w.here d)).2.1,(route_tag (w.proxy d)).1,(route_tag (w.proxy d)).2.1]
    exact w.label.echo _ (mem_inter.mp d).2 n
  · intro i d j p
    rw [(route_tag (w.here d)).2.1,(route_tag (w.here p)).2.1,w.area d p]
    exact w.label.group _ (mem_inter.mp d).2 _ (mem_inter.mp p).2
  · intro i d b
    rw [w.tier d] at b
    have f := (w.alternative d).resolve_right (fun p => p.2 b)
    rw [current_free f,(route_tag (w.here d)).2.2.2]
    exact w.label.first _ (mem_inter.mp d).2 b
  intro i d b
  rw [w.tier d] at b
  have f := (w.alternative d).resolve_right (fun p => p.2 b)
  rw [weight,current_free f]
  exact w.label.tone _ (mem_inter.mp d).2 b

theorem Force.input_next (a : i ∈ (keepV)) :
    Input ι χ z (cur i).area (incoming cur i)
      (Gate.incoming (steer motor) i) (Gate.ink (steer motor) i) := by
  have d := w.trim.sub a
  by_cases f : Free e P i
  · rw [incoming,current_free f,(w.same d f).1,(w.same d f).2.1]
    exact w.trim.input i a
  obtain ⟨p,c⟩ := (w.alternative d).resolve_left f
  have q := (w.star p c).2.2.2.1
  rw [incoming,w.swap_star p c,(w.switched d f).1,(w.switched d f).2.1]
  exact .unit ((q.2 _).mpr q.1)

theorem Force.keys_next : Keys (keepV) (rest) cur r (Gate.family (steer motor)) := by
  have u := w.trim.keys
  refine ⟨?_,?_,?_⟩
  · intro i p d
    rw [w.tier p]; exact u.fresh i p d
  · intro i p j q d b
    rw [w.tier p,w.area p q]; exact u.hits i p j q d b
  intro i p j q
  have a := (mem_inter.mp p).2
  have b := (mem_inter.mp q).2
  rw [w.tier a,w.area a b,(route_names (w.here a)).2.2.1,(route_names (w.here b)).2.2.1]
  exact u.group _ p _ q

end NR15.Root.Display
