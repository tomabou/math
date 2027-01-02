import NR15.Root.HaulCover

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

variable {p₃ q₃ p₄ q₄ k₂ lim : ℕ} {x₂ x₃ : Stroll.Place I F}

variable (f₀ : Initial K h ρ ι χ U W N permit v a kit level ε X r k₁)
    (f₂ : Paused K h ρ ι χ U W N permit v kit a b₀ p₀ q₀ lim)
    (f₁ : Route K h ρ ι χ U W N permit v (rate (plan kit)) lim p₀ q₀ b₀ x₁ p₁ q₁)

def ChainEnd (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) (kit : Kit) (a b : Place I F) (p q i : ℕ) :=
  (i = 0 ∧ b.S = ∅) ∨
    ∃ z p₀ q₀ p₁ q₁ lim j, i = j+1 ∧
      Paused K h ρ ι χ U W N permit v kit a z p₀ q₀ lim ∧
      Route K h ρ ι χ U W N permit v (rate (plan kit)) lim p₀ q₀ z b p₁ q₁ ∧
      p = p₀+p₁ ∧ q = q₀+q₁ ∧ Gate.tests z.d.1 ≤ j

include f₀ f₂ f₁
theorem Paused.chosen (y : Reply kit a x₁ v (p₀+p₁) (q₀+q₁) P i rep m)
    (p : i ≠ 0 ∨ x₁.S = ∅) :
    ChainEnd K h ρ ι χ U W N permit v kit a x₁ (p₀+p₁) (q₀+q₁) i := by
  rcases y.found.chosen.correct with ⟨rfl,_⟩|⟨j,_,rfl,_,u⟩
  · exact .inl ⟨rfl,p.resolve_left (not_not.mpr rfl)⟩
  refine .inr ⟨_,_,_,_,_,_,j,rfl,f₂,f₁,rfl,rfl,?_⟩
  by_contra! z
  exact f₂.denied ⟨⟨_,_,f₁.path.motion.stride⟩,f₀.print f₁.path.stop⟩
    y.settled _ z P u.sub u.ok

end NR15.Root.Haul
