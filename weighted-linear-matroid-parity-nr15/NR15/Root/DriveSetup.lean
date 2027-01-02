import NR15.Root.HaulRun

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Drive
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

open Gate.Track
variable {k₁ : ℕ} {ω₁ : ℝ} {x₁ : Stroll.Place I F}

open Haul
variable {a₀' : Place I F} {p' q' : ℕ} {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}
structure Setup (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) (z a : Place I F) (p q : ℕ) (kit : Kit) (level : Level) (ε : ℝ)
    (X r k : ℕ) : Prop where
  start : Good K h ρ ι χ U W N permit v a
  desk : Cargo.Open K h ρ ι χ W a.S N permit ε X r v
  permitAll : allowed ι W permit
  clear : a.d = Marks.blank a.c
  base : Good K h ρ ι χ U W N permit v z
  clean : Haul.blank z
  flow : Flow v.1.2 z.c a.c p q
  space : room kit h χ v a
  context : Context kit level
  rates : Gate.Rates (plan kit) v.1.1.1 ε k level.τ


variable (f₀ : Setup K h ρ ι χ U W N permit v a₀' a p' q' kit level ε X r k₁)

    (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
    (run : Running kit level (panel a₀'.c) (ink v a₀'.c) cache)
include f₀ f₁
theorem Setup.size : Size (plan kit) b₀.c b₀.d := by
  obtain ⟨u,s,l⟩ := f₀.space
  have t := f₁.motion.stride
  rw [f₀.clear] at t
  have x := t.flow.size
  have y := t.flow.black
  have z : Gate.size b₀.d.1 ≤ 2*p₀ := t.size.trans_eq (Nat.zero_add _)
  have j : Gate.tests b₀.d.1 ≤ 2*p₀ := t.count.trans_eq (Nat.zero_add _)
  have d := f₁.motion.drops.plain
  have e := f₁.motion.drops.ink
  exact ⟨f₀.rates.frame.big,by omega,by omega,by omega,f₀.context.large⟩

omit f₁ in
theorem Setup.print {b : Place I F} (w : Good K h ρ ι χ U W N permit v b) :
    Display.Printed K W ι χ v.1.2 (mass b.c) (notes b.c) (ink v b.c) :=
  Haul.print w f₀.desk.office f₀.permitAll


theorem Setup.stride :
    Stride v.1.2 a₀'.c (Marks.blank a₀'.c) b₀.c b₀.d (2*(p'+p₀)) (q'+q₀) := by
  have t : Stride v.1.2 a₀'.c (Marks.blank a₀'.c) a.c a.d (2*p') q' := by
    rw [f₀.clear]
    refine ⟨f₀.flow.weaken (by omega) le_rfl,⟨le_rfl,le_rfl,?_,?_⟩,
        Nat.zero_le _,?_,Nat.zero_le _⟩
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    · exact fun _ h => (Nat.not_lt_zero _ h).elim
    exact Nat.le_add_right _ _
  rw [Nat.mul_add]
  exact t.trans f₁.motion.stride

theorem Setup.measure :
    Gate.Census.Measured (panel a₀'.c) (panel b₀.c) b₀.d.1 (meter b₀.c b₀.d (p'+p₀) (q'+q₀)) :=
  measured (f₀.stride f₁)

theorem Setup.frame :
    Gate.Horizon.Frame (plan kit) (panel a₀'.c) (panel b₀.c) (ink v a₀'.c) (ink v b₀.c)
      b₀.d.1 (meter b₀.c b₀.d (p'+p₀) (q'+q₀)) := by
  have r := f₀.stride f₁
  have p := f₀.base.rack.packed
  have q := f₁.stop.rack.packed
  have y := f₀.print f₁.stop
  have d := r.flow.span.raw q.table p.shot (Display.ground p.surface p.ready) f₀.clean.2
    (f₀.print f₀.base) y
  have t := f₁.stop.clear.use y q.layout.short
  obtain ⟨g,u⟩ := (f₀.size f₁).board q.layout.short
  exact ⟨d,calibrated r t,⟨d.firm,g,u,f₀.context.large⟩,t,(f₀.size f₁).tests,(f₀.size f₁).sum⟩

end NR15.Root.Drive
