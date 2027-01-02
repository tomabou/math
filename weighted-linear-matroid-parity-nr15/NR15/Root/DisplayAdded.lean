import NR15.Root.DisplayShelf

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

theorem Shelf.fresh : Snapshot ι χ m z e' H V g B Y (Gate.extent B) t := by
  have f := w.shot
  have d : ∀ i ∈ H, g i = r i := fun _ a => v.repr _ (f.size _ (more a))
  have c : ∀ i ∈ H, e' i = e i := fun _ a => v.agree _ (f.size _ (more a))
  refine ⟨(f.panel.cast c).rename d,(f.label.cast c).rename d,by rw [plus_eq d];exact f.focus,
    ⟨?_,?_⟩,by rw [plus_eq d]; exact f.size,le_rfl,f.units⟩
  · rw [plus_eq d]; exact f.window.unit
  rw [plus_eq d,plus_eq (R:=V ∩ H) (fun i m => d i (mem_inter.mp m).2)]
  exact f.window.path

theorem Shelf.extended :
    Span B Y z (grow B n p) (write Y (Gate.extent B) n a₀) z' t m :=
  w.layout.toClock.span v.start v.credit

include u

theorem Shelf.spike : Spike K h ρ S U R V J e' q := by
  have x := w.surface.cast (e':=e') (fun _ d => v.agree _ (w.size _ d))
  refine ⟨x.toFile,x.bound,v.pack,u.yard,u.free,u.off,?_,?_⟩
  · intro i d
    rw [domain,weight,v.agree _ (w.size _ (x.sub d))]
    exact u.wall i d
  intro i d j b
  exact (w.size i d).trans_le (in_zone.mp (v.all.subset (more b))).1

end NR15.Root.Display
