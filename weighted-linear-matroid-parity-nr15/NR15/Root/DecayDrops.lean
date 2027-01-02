import NR15.Root.DecayChange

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

def left (h : I → I) (S : Finset I) (V : Finset ℕ) (e : ℕ → Role I F) :=
  value h V e S
def right (h : I → I) (χ : I → Bool) (S : Finset I) (V : Finset ℕ) (e : ℕ → Role I F) :=
  value h V e (rich h χ S)

structure Drops (h : I → I) (χ : I → Bool) (S : Finset I) (V : Finset ℕ) (e : ℕ → Role I F)
    (k₀ : I → I) (T : Finset I) (V' : Finset ℕ) (e' : ℕ → Role I F) (p q : ℕ) : Prop where
  plain : p + left k₀ T V' e' ≤ left h S V e
  ink : q + right k₀ χ T V' e' ≤ right h χ S V e

theorem Drops.refl (h : I → I) (χ : I → Bool) (S : Finset I)
    (V : Finset ℕ) (e : ℕ → Role I F) : Drops h χ S V e h S V e 0 0 :=
  ⟨(Nat.zero_add _).le,(Nat.zero_add _).le⟩

theorem Drops.trans {k₁ : I → I} {V'' : Finset ℕ} {e'' : ℕ → Role I F}
    (a : Drops h χ S V e k₀ T V' e' p₀ q₀)
    (b : Drops k₀ χ T V' e' k₁ Z V'' e'' p₁ q₁) :
    Drops h χ S V e k₁ Z V'' e'' (p₀+p₁) (q₀+q₁) :=
  ⟨by have := a.plain; have := b.plain;omega,
    by have := a.ink; have := b.ink;omega⟩

theorem Drops.trim (a : Drops h χ S V e k₀ T V' e' p₀ q₀)
    (b : p₁ ≤ p₀) (c : q₁ ≤ q₀) : Drops h χ S V e k₀ T V' e' p₁ q₁ :=
  ⟨(Nat.add_le_add_right b _).trans a.plain,(Nat.add_le_add_right c _).trans a.ink⟩

theorem release (p : A₁ ⊆ A₀) (v : A₀ \ A₁ ⊆ T)
    (a : ∀ x ∈ A₁, 0 < level h V e x)
    (b : ∀ x ∈ T, level h V' e' x = level h V e x) :
    A₁.card + value h V' e' (A₀ \ A₁) ≤ value h V e A₀ := by
  have g : A₁.card ≤ value h V e A₁ := by
    rw [show A₁.card = ∑ _x ∈ A₁, (1:ℕ) by simp]
    exact sum_le_sum a
  unfold value at *
  rw [←sum_sdiff p,add_comm (A₁.card)]
  exact Nat.add_le_add (sum_le_sum fun _ m => (b _ (v m)).le) g

theorem improve (p : A₁ ⊆ A₀)
    (a : ∀ x ∈ A₁, level h V' e' x + 1 ≤ level h V e x)
    (b : ∀ x ∈ A₀ \ A₁, level h V' e' x = level h V e x) :
    A₁.card + value h V' e' A₀ ≤ value h V e A₀ := by
  have g : value h V' e' A₁ + A₁.card ≤ value h V e A₁ := by
    unfold value
    rw [show A₁.card = ∑ _x ∈ A₁, (1:ℕ) by simp,←sum_add_distrib]
    exact sum_le_sum a
  unfold value at *
  rw [←sum_sdiff p (f:=level h V e),←sum_sdiff p (f:=level h V' e'),add_comm A₁.card,add_assoc]
  exact Nat.add_le_add (sum_le_sum fun _ m => (b _ m).le) g

end NR15.Root.Decay
