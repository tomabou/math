import NR15.Root.DisplayCopies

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

theorem Force.panel_next : Panel ι χ m z cur (rest) (keepV) r (steer motor) := by
  have u := w.trim
  refine ⟨u.toPlaces,by rw [w.rows],fun i d => u.transitAt i d,?_,?_,?_,
    fun i d => w.input_next d,?_,w.keys_next,fun i d j v => w.copies d v,?_,?_,?_,?_⟩
  · intro i d
    rw [current_out]; exact (route_names (w.proxy d)).1.trans (u.out _ d)
  · intro i d
    rw [current_out]; exact (route_names (w.proxy d)).2.1.trans (u.hue _ d)
  · intro i d g
    rw [(route_names (w.here d)).1,(route_names (w.here d)).2.1]
    exact u.proxy i d g
  · intro i d g
    have a := u.sub d
    have q := no_change (w.proxy a)
      (by rw [w.relay_switch (mem_inter.mp a).2 g]; decide)
    rw [q.1,q.2.1]; exact u.echo i d g
  · intro i d j v p q
    rw [preserved_gate (w.proxy d) (w.here (u.sub v)) w.limit]
    exact u.before _ d _ v p (fun f => q ((w.area d (u.sub v)).mpr f))
  · intro i d j v p
    rw [preserved_gate (w.proxy d) (w.here (u.sub v)) w.limit]
    exact u.mask _ d _ v ((w.area d (u.sub v)).mp p)
  · intro i d p
    rw [preserved_gate (w.here d) (w.proxy d) w.limit]; exact u.feed _ d p
  intro i d j v p k g
  rw [preserved_gate (w.proxy g) (w.here (u.sub d)) w.limit,
    preserved_gate (w.proxy g) (w.here (u.sub v)) w.limit]
  exact u.gateCopy _ d _ v ((w.area (u.sub d) (u.sub v)).mp p) k g

end NR15.Root.Display
