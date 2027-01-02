import NR15.Root.StrollPlace

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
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


variable {a b₀ a₁' a₂' : Place I F}

variable (w : Good K h ρ ι χ U W N permit v a)
    (y₁ : Cargo.Open K h ρ ι χ W a.S N permit ε X r v)
    (u : Hall.Last K h ρ a.S U a.R a.V a.H a.e i)
include w u
local notation "A₁" => Role.area (Place.e a i)
local notation "V₁" => below (Place.e a) (A₁) (Place.V a)
local notation "R₁" => below (Place.e a) (A₁) (Place.R a)
local notation "H₁" => below (Place.e a) (A₁) (Place.H a)
local notation "k₁" => Place.c a

omit w in
theorem active : (A₁).Nonempty := u.nonempty (u.sub u.at)

theorem time_top : tick (k₁) + 1 + (A₁).card < cap (k₁) := by
  have b : (A₁).card ≤ Decay.left h a.S a.V a.e := by
    apply (card_le_card u.inside).trans
    rw [show a.S.card = ∑ _x ∈ a.S, (1:ℕ) by simp]
    exact sum_le_sum fun _ d => Decay.positive u.toFile d
  have := w.time
  have := card_pos.mpr (active u)
  omega

theorem pop_out :
    Rack K h ρ ι χ (a.S \ (A₁)) U W N permit v (R₁) (V₁) (H₁) a.e a.g
      (pop a.c) a.p a.q :=
  pop_ok w.rack u (by have := time_top w u;omega)

include y₁
local notation "showing" => peek v (k₁)

theorem in_hand : Vault.Pointed ι (A₁) (take a.c) :=
  w.rack.packed.pointed u y₁.office.bij

theorem peek_size : (showing).1.1 = (A₁).card := (in_hand w y₁ u).size

theorem peek_ink : (showing).2.2 = (rich h χ (A₁)).card :=
  heavy_count (in_hand w y₁ u) (u.yard.sub u.inside u.all)
    (y₁.thin u.inside).office.names (fun _ p => y₁.office.color _ ((w.rack.packed.fits u).size p))

theorem peek_top :
    if (showing).2.1.2 then
      ∃ x, UnitStar h x (A₁) ∧ (showing).2.1.1 = ι x
    else ¬ ∃ x, UnitStar h x (A₁) :=
  profile_center (in_hand w y₁ u) (u.yard.sub u.inside u.all)
    (y₁.thin u.inside).office.names (active u)

theorem billed : Cargo.Capped ε X r v χ (A₁) :=
  (y₁.thin u.inside).capped (w.rack.packed.fits u) (active u)

end NR15.Root.Stroll
