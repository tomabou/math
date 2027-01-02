import NR15.Root.Haul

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

variable (f₁ : Cargo.Flow m c c' p₀ q₀)
include f₁
local notation "band" => Gate.bandSites (panel c') (mass c) (mass c')
local notation "rise" => Finset.filter (fun i => (mass c) ≤ i ∧ i < (mass c')) (Gate.rows (panel c'))

theorem band_count : (band).card ≤ p₀ := by
  have d := extent_gap f₁.span.bound (P:=band) (fun _ r => (mem_filter.mp r).2)
  exact Nat.le_of_add_le_add_left (by rw [add_comm]; exact d.trans f₁.size)

theorem band_black : (DP.dark (band) (Gate.ink (panel c'))).card ≤ 3*q₀ := by
  let X := DP.dark (band) (Gate.ink (panel c'))
  have u : X ⊆ Gate.sites (panel c') := (filter_subset ..).trans (filter_subset ..)
  have d : X.image (Gate.family (panel c')) ⊆ reserved (panel c') \ reserved (panel c) := by
    intro i p
    obtain ⟨j,y,rfl⟩ := mem_image.mp p
    obtain ⟨m,n⟩ := has_ink (mem_filter.mpr ⟨u y,(mem_filter.mp y).2⟩)
    refine mem_sdiff.mpr ⟨n,?_⟩
    intro w
    obtain ⟨k,t,_,e⟩ := Cargo.reserve.mp w
    have b := (mem_filter.mp (mem_filter.mp y).1).2.1
    exact f₁.span.fresh _ t _ m (fun r => (Gate.row.mp (Gate.sub _ r)).1.not_ge b)
      ((f₁.span.family _ (Gate.sub _ t)).trans e)
  have z := card_le_card d
  rw [card_image_iff.mpr (family_keys u),card_sdiff_of_subset (span_charge f₁.span).2] at z
  exact z.trans (by have := increase_sites f₁;omega)

theorem rise_count : (rise).card ≤ p₀ := by
  have d := extent_gap f₁.span.bound (P:=rise) (fun _ r => (mem_filter.mp r).2)
  exact Nat.le_of_add_le_add_left (by rw [add_comm]; exact d.trans f₁.size)

theorem rise_black : (DP.dark (rise) (Gate.hue (panel c'))).card ≤ 3*q₀ := by
  have d : DP.dark (rise) (Gate.hue (panel c')) ⊆ darkRows (panel c') \ darkRows (panel c) := by
    intro i p
    obtain ⟨w,n⟩ := mem_filter.mp p
    obtain ⟨g,l,_⟩ := mem_filter.mp w
    exact mem_sdiff.mpr ⟨Cargo.row.mpr ⟨g,n⟩,fun z => (Gate.row.mp (Cargo.row.mp z).1).1.not_ge l⟩
  have z := card_le_card d
  rw [card_sdiff_of_subset (span_charge f₁.span).1] at z
  exact z.trans (by have := increase_rows f₁;omega)

end NR15.Root.Haul
