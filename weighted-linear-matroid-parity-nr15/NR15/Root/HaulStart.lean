import NR15.Root.HaulReply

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

open Gate.Track
variable {k₁ : ℕ} {ω₁ : ℝ} {x₁ : Stroll.Place I F}

def balance (kit : Kit) (level : Level) (v : Desk F) (c : Canvas F) (cache : Cache F) :=
  potential kit level (panel c) (ink v c) cache

def room (kit : Kit) (h : I → I) (χ : I → Bool) (v : Desk F) (a : Place I F) :=
  let u := plan kit
  let L := Decay.left h a.S a.V a.e
  let R := Decay.right h χ a.S a.V a.e
  v.1.2 ≤ Gate.tall u ∧ mass a.c + 4*L ≤ Gate.tall u ∧
    Cargo.load a.c + 3*R ≤ Gate.short u

structure Initial (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) (a : Place I F) (kit : Kit) (level : Level) (ε : ℝ)
    (X r k : ℕ) : Prop where
  start : Good K h ρ ι χ U W N permit v a
  desk : Cargo.Open K h ρ ι χ W a.S N permit ε X r v
  permitAll : allowed ι W permit
  clean : blank a
  space : room kit h χ v a
  context : Context kit level
  rates : Gate.Rates (plan kit) v.1.1.1 ε k level.τ

variable (f₀ : Initial K h ρ ι χ U W N permit v a kit level ε X r k₁)
    (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
include f₀ f₁

theorem Initial.size : Size (plan kit) b₀.c b₀.d := by
  obtain ⟨u,s,l⟩ := f₀.space
  have t := f₁.motion.stride
  rw [f₀.clean.1] at t
  have x := t.flow.size
  have y := t.flow.black
  have z : Gate.size b₀.d.1 ≤ 2*p₀ := t.size.trans_eq (Nat.zero_add _)
  have j : Gate.tests b₀.d.1 ≤ 2*p₀ := t.count.trans_eq (Nat.zero_add _)
  have d := f₁.motion.drops.plain
  have e := f₁.motion.drops.ink
  exact ⟨f₀.rates.frame.big,by omega,by omega,by omega,f₀.context.large⟩

omit f₁ in
theorem Initial.print {b : Place I F} (w : Good K h ρ ι χ U W N permit v b) :
    Display.Printed K W ι χ v.1.2 (mass b.c) (notes b.c) (ink v b.c) :=
  Haul.print w f₀.desk.office f₀.permitAll

theorem Initial.frame :
    Gate.Horizon.Frame (plan kit) (panel a.c) (panel b₀.c) (ink v a.c) (ink v b₀.c)
      b₀.d.1 (meter b₀.c b₀.d p₀ q₀) :=
  Haul.frame f₁ f₀.clean f₀.desk.office f₀.permitAll (f₀.size f₁)

end NR15.Root.Haul
