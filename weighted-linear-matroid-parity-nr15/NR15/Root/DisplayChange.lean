import NR15.Root.DisplayPanelNext
import NR15.Root.HallApply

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

variable (hz : z'.1 = z.1)
  (hd : Printed M Z₀ ι χ m l z' D)

theorem Force.ground : Ground Z₀ cur (rest) (keepV) := by
  constructor
  · intro i d
    rw [current_out]; exact (w.saved (mem_inter.mp d).1).2.2
  intro i d
  have a := (mem_inter.mp d).1
  rw [w.kept_area a]
  exact (w.stock (mem_retained.mp a).1).trans w.support

theorem Force.cols : Gate.cols (steer motor) = plus r (keepV) := by
  rw [← w.panel_next.cols,← w.rows,inter_eq_left.mpr (Gate.sub _)]

include hz
theorem Force.reset : Panel ι χ m z' cur (rest) (keepV) r (steer motor) := by
  refine w.panel_next.register ?_ ?_
  · intro a A b; rw [hz]; exact b
  intro i a g
  rw [hz]
  exact (w.panel_next.echo _ (w.trim.transit _ a g) g).2.2

include hd
theorem Force.change : Pipe.Change B (steer motor) D (rewired T₀ e P V) (rest) (keepV) r := by
  have f := (w.reset hz).firm hd w.ground w.rows
  refine ⟨w.rows,w.cols,rfl,fun i d => (route_names d).2.1,?_,?_,?_,f.pure,
    fun i d j b a => (f.same _ d _ b a).2⟩
  · intro i d g
    exact (no_change (Gate.sub _ d) (fun q =>
      g (w.tick.mp (ticked.mpr ⟨(in_steer.mp (Gate.sub _ d)).1,q⟩)))).2.1
  · intro i d j b
    rw [(route_names (Gate.sub _ d)).2.2.1,(route_names (Gate.sub _ b)).2.2.1]
    exact Iff.rfl
  rw [w.cols]; exact fun i d j b => w.consistent d b

end NR15.Root.Display
