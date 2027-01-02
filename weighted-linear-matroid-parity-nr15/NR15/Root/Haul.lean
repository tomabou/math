import NR15.Root.StrollSuccess
import NR15.Track.Renewable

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

theorem family_keys (w : P ⊆ Gate.sites B) : Set.InjOn (Gate.family B) P := by
  intro i h j p q
  have x := w h
  have y := w p
  have a := (Gate.chief_eq (Gate.sites_col x) (Gate.sites_col y)).mpr q
  rw [Gate.chief_spec x,Gate.chief_spec y] at a
  exact a

theorem has_ink (w : i ∈ Gate.Alight.blackSites B) :
    i ∈ Gate.cols B ∧ Gate.family B i ∈ reserved B := by
  obtain ⟨a,d⟩ := mem_filter.mp w
  exact ⟨Gate.sites_col a,Cargo.reserve.mpr ⟨i,Gate.sites_col a,.inl d,rfl⟩⟩

theorem dark_sites : (Gate.Alight.blackSites B).card ≤ (reserved B).card := by
  rw [←card_image_iff.mpr (family_keys
    (show Gate.Alight.blackSites B ⊆ Gate.sites B from filter_subset ..))]
  exact card_le_card (image_subset_iff.mpr fun _ h => (has_ink h).2)

theorem extent_gap (w : Gate.extent B ≤ Gate.extent C)
    (u : ∀ i ∈ P, Gate.extent B ≤ i ∧ i < Gate.extent C) :
    P.card + Gate.extent B ≤ Gate.extent C := by
  have q : P ⊆ Ico (Gate.extent B) (Gate.extent C) := fun _ m => mem_Ico.mpr (u _ m)
  have r := card_le_card q
  rw [Nat.card_Ico] at r
  omega

variable (f₁ : Cargo.Flow m c c' p₀ q₀)
include f₁

theorem increase_rows : (darkRows (panel c')).card ≤ (darkRows (panel c)).card + 3*q₀ := by
  have a := card_le_card (span_charge f₁.span).2
  have b := f₁.black
  unfold Cargo.load Cargo.charge at b
  omega

theorem increase_sites : (reserved (panel c')).card ≤ (reserved (panel c)).card + 3*q₀ := by
  have a := card_le_card (span_charge f₁.span).1
  have b := f₁.black
  unfold Cargo.load Cargo.charge at b
  omega

end NR15.Root.Haul
