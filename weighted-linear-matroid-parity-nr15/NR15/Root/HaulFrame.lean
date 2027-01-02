import NR15.Root.HaulMeter
import NR15.Root.DisplayRaw

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Haul
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}


variable {a b₀ a₁' a₂' : Stroll.Place I F}

open Stroll WP.Wire
variable {kit : Gate.Track.Kit} {level : Gate.Track.Level} {u₀ : Gate.Spec}
    {cache cache' : Gate.Track.Cache F} {rep : Gate.Horizon.Report F}
    {D' : Port.Factors F} {β : Bool}

def ink (v : Desk F) (c : Canvas F) :=
  Carrier.overlay v.1.2 (mass c) v.1.1.1 (notes c)

def allowed (ι : I → ℕ) (W : Finset I) (permit : ℕ → Finset I → Prop) :=
  ∀ x ∈ W, ∀ S ⊆ W, permit (ι x) S

theorem print (a₀ : Good K h ρ ι χ U W N permit v a)
    (z : Office K h ρ ι χ W S v) (b : allowed ι W permit) :
    Display.Printed K W ι χ v.1.2 (mass a.c) (notes a.c) (ink v a.c) := by
  obtain ⟨_,_,_,_,y⟩ := a₀.rack.cache
  exact Display.printed y z.grade z.visible z.room b _

def blank (a : Place I F) :=
  a.d = Marks.blank a.c ∧ Gate.rows (panel a.c) = Pipe.plus a.g a.H

structure Size (u : Gate.Spec) (c : Canvas F) (d : Diary F) : Prop where
  short : Gate.short u ≤ Gate.tall u
  sum : mass c + Gate.size d.1 ≤ Gate.tall u
  tests : Gate.tests d.1 ≤ Gate.tall u
  black : Cargo.load c ≤ Gate.short u
  height : Gate.tall u < 2^Gate.height u

theorem Size.board (z : Size u₀ c d₀) (g : Gate.sources (panel c) ≤ mass c) :
    Gate.Fit (Gate.tall u₀) (Gate.short u₀) (panel c) ∧
      (Gate.Alight.blackSites (panel c)).card ≤ Gate.short u₀ :=
  ⟨⟨z.short,(Nat.le_add_right _ _).trans z.sum,(Nat.le_add_right _ _).trans z.black,g⟩,
    dark_sites.trans ((Nat.le_add_left _ _).trans z.black)⟩

variable (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (t₀ : blank a)
include f₁ t₀

theorem measure :
    Gate.Census.Measured (panel a.c) (panel b₀.c) b₀.d.1 (meter b₀.c b₀.d p₀ q₀) := by
  have r := f₁.motion.stride
  rw [t₀.1] at r
  exact measured r

theorem frame (z : Office K h ρ ι χ W S v) (b : allowed ι W permit)
    (f : Size u₀ b₀.c b₀.d) :
    Gate.Horizon.Frame u₀ (panel a.c) (panel b₀.c) (ink v a.c) (ink v b₀.c)
      b₀.d.1 (meter b₀.c b₀.d p₀ q₀) := by
  have r := f₁.motion.stride
  have p := f₁.start.rack.packed
  have q := f₁.stop.rack.packed
  have y := print f₁.stop z b
  have d := r.flow.span.raw q.table p.shot (Display.ground p.surface p.ready) t₀.2
    (print f₁.start z b) y
  have t := f₁.stop.clear.use y q.layout.short
  rw [t₀.1] at r
  obtain ⟨g,u⟩ := f.board q.layout.short
  exact ⟨d,calibrated r t,⟨d.firm,g,u,f.height⟩,t,f.tests,f.sum⟩

end NR15.Root.Haul
