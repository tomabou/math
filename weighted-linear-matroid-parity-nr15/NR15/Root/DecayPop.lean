import NR15.Root.DecayDrops

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Decay
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo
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



variable {A₀ A₁ A₂ T Z : Finset I} {l₀ : I} {k₀ : I → I}

variable (u : Hall.Last K h ρ S U R V H₀ e i)
local notation "top" => Role.area (e i)
local notation "R₁" => below e (top) R
local notation "V₁" => below e (top) V
variable (w : File K h ρ (S \ (e i).area) U (below e (e i).area R) (below e (e i).area V) e)
include u w

omit u w in
theorem rich_diff (h : I → I) (χ : I → Bool) (S Q : Finset I) :
    rich h χ S \ rich h χ Q ⊆ S \ Q := by
  rw [←rich_sdiff]
  exact rich_sub ..

theorem retire : Drops h χ S V e h (S \ (top)) (V₁) e (top).card (rich h χ (top)).card := by
  have a (x : I) (p : x ∈ S \ (top)) := remove u.toFile w p
  have b (x : I) (p : x ∈ (top)) := positive u.toFile (u.inside p)
  constructor
  · exact release u.inside (Subset.refl _) b a
  unfold right
  rw [rich_sdiff]
  exact release (rich_mono u.inside) (rich_diff ..) (fun _ p => b _ (rich_sub _ _ _ p)) a

theorem divided (y : File K h ρ S U R' V' e')
    (d : Successor h ((top).card/2) (R₁) (V₁) V' e e')
    (p : ¬∃ x, UnitStar h x (top)) :
    Drops h χ S V e h S V' e' (top).card (rich h χ (top)).card := by
  have y' : File K h ρ ((S \ (top)) ∪ (top)) U R' V' e' := by
    rw [sdiff_union_of_subset u.inside];exact y
  have l : Disjoint (S \ (top)) (top) :=
    disjoint_left.mpr (fun _ q r => (mem_sdiff.mp q).2 r)
  have a (x : I) (s : x ∈ S \ (top)) := (kept w y' d s).trans (remove u.toFile w s)
  have b (x : I) (s : x ∈ (top)) : level h V' e' x + 1 ≤ level h V e x := by
    rw [level_at u.toFile u.at s]
    exact smaller_level w y' d rfl l s (Subset.refl _) p
  exact ⟨improve u.inside b a,improve (rich_mono u.inside)
    (fun _ z => b _ (rich_sub _ _ _ z)) (fun _ y => a _ (rich_diff _ _ _ _ y))⟩

end NR15.Root.Decay
