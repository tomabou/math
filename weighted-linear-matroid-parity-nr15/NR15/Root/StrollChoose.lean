import NR15.Root.StrollWalk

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

variable {b₂ b₃ : Place I F} {p₃ p₄ q₃ q₄ : ℕ}

def Chooses (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) (a b : Place I F) (p q i : ℕ) :=
  ∃ b₁ b₂ p₁ q₁ p₂ q₂ p₃ q₃ Q x s l,
    March K h ρ ι χ U W N permit v a b₁ p₁ q₁ ∧
    Event K h ρ ι χ U W v b₁ b₂ p₂ q₂ ∧
    Ring K h ρ ι χ U W v b₁ b₂ Q x s l ∧
    Gate.tests b₁.d.1 ≤ i ∧ i < Gate.tests b₂.d.1 ∧
    March K h ρ ι χ U W N permit v b₂ b p₃ q₃ ∧
    p = p₁+p₂+p₃ ∧ q = q₁+q₂+q₃

variable (f₁ : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
include f₁

theorem March.choose (p : Gate.tests a.d.1 ≤ i) (q : i < Gate.tests b₀.d.1) :
    Chooses K h ρ ι χ U W N permit v a b₀ p₀ q₀ i := by
  induction f₁ with
  | idle => omega
  | @more a b c r s t u ok y z ih =>
    by_cases k : i < Gate.tests b.d.1
    · rcases y.form with h|⟨Q,x,s,l,g⟩
      · rw [h.2] at p;omega
      exact ⟨a,b,0,0,_,_,_,_,Q,x,s,l,.idle ok,y,g,p,k,z,by omega,by omega⟩
    obtain ⟨b₁,b₂,p₁,q₁,p₂,q₂,p₃,q₃,Q,x,s,l,t₁,t₂,g,h,d,v,y',z'⟩ := ih (not_lt.mp k) q
    exact ⟨b₁,b₂,r+p₁,_,_,_,_,_,Q,x,s,l,.more ok y t₁,t₂,g,h,d,v,by omega,by omega⟩

theorem March.one_step (y : Event K h ρ ι χ U W v b₀ b₂ p₁ q₁)
    (w : Good K h ρ ι χ U W N permit v b₂) :
    March K h ρ ι χ U W N permit v a b₂ (p₀+p₁) (q₀+q₁) :=
  f₁.trans (.more f₁.stop y (.idle w))

end NR15.Root.Stroll
