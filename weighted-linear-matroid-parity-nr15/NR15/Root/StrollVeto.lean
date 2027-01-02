import NR15.Root.StrollChoose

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

variable {rate : Rate} {D' : Port.Factors F}
    (rg : Ring K h ρ ι χ U W v a b₀ Q x s l)
include rg
theorem Ring.tips (p : i < l.length) : ∀ α, forkPair x l[i] α ∈ W :=
  ends_in rg.line.arms.star rg.fits.size rg.line.arms p

theorem Ring.slot (p : i < l.length) :
    Dock ι χ (forkPair x l[i]) b₀.d b₀.c (Gate.tests a.d.1+i) := by
  rw [rg.marks]; exact enter rg.line p

theorem Ring.find (p : Gate.tests a.d.1 ≤ j) (q : j < Gate.tests b₀.d.1) :
    ∃ i, ∃ h : i < l.length, j = Gate.tests a.d.1+i ∧
      Dock ι χ (forkPair x l[i]) b₀.d b₀.c j := by
  rw [rg.marks] at q ⊢
  exact every rg.line p q

theorem Ring.contains (p : y ∈ Q) (q : y ≠ x) :
    ∃ i, ∃ h : i < l.length, l[i] = y :=
  List.mem_iff_getElem.mp ((rg.line.arms.all _).mpr ⟨p,q⟩)

theorem Ring.earlier (p : y ∈ Q) (q : y ≠ x)
    (u : i < l.length) (z : ρ l[i] < ρ y) :
    ∃ j, ∃ h : j < l.length, j < i ∧ l[j] = y := by
  obtain ⟨j,t,rfl⟩ := rg.contains p q
  refine ⟨j,t,?_,rfl⟩
  by_contra! k
  rcases k.eq_or_lt with h|h
  · subst j;exact lt_irrefl _ z
  exact z.not_ge (List.pairwise_iff_getElem.mp rg.line.arms.order i j u t h).1

variable (g₁ : Good K h ρ ι χ U W N permit v b₀)
    (w₁ : WindowAt K W ι χ v.1.2 b₀.c c' b₀.d d₁ D)
    (p₁' : Gate.Settled (panel c') D mask)
include g₁ w₁ p₁'
theorem Ring.veto
    (y₁ : ∀ j < Gate.tests b₀.d.1, Gate.denied (panel c') D d₁.1 j)
    (p : y ∈ Q) (q : y ≠ x) :
    ¬ ∃ P ⊆ b₀.R, Hall.test K b₀.V b₀.e (forkPair x y) (incoming b₀.e) P := by
  obtain ⟨i,t,rfl⟩ := rg.contains p q
  rintro ⟨P,m,u⟩
  exact ((rg.slot t).off g₁.rack (rg.tips t) w₁ p₁').mp
    (y₁ _ (rg.slot t).valid) P m u

theorem Ring.higher (d : i < l.length)
    (y₁ : ∀ j < Gate.tests a.d.1+i, Gate.denied (panel c') D d₁.1 j)
    (p : y ∈ Q) (q : y ≠ x) (z : ρ l[i] < ρ y) :
    ¬ ∃ P ⊆ b₀.R, Hall.test K b₀.V b₀.e (forkPair x y) (incoming b₀.e) P := by
  obtain ⟨j,t,u,rfl⟩ := rg.earlier p q d z
  rintro ⟨P,m,v⟩
  exact ((rg.slot t).off g₁.rack (rg.tips t) w₁ p₁').mp
    (y₁ _ (Nat.add_lt_add_left u _)) P m v

end NR15.Root.Stroll
