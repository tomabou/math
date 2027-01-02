import NR15.Root.MarksStride

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Marks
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
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

def WindowAt (K : Matrix I I F) (W : Finset I) (ι : I → ℕ) (χ : I → Bool)
    (m : ℕ) (c c' : Canvas F) (d₀ d₁ : Diary F) (D : Port.Factors F) :=
  (∃ p q, Stride m c d₀ c' d₁ p q) ∧ Printed K W ι χ m (mass c') (notes c') D

structure Clear (K : Matrix I I F) (W : Finset I) (ι : I → ℕ) (χ : I → Bool)
    (m : ℕ) (c : Canvas F) (d₀ : Diary F) : Prop where
  ready : ∀ ⦃c' d₁ D⦄, WindowAt K W ι χ m c c' d₀ d₁ D →
    ∀ i < Gate.size d₀.1, Colored (Gate.rows (panel c')) (Gate.hue (panel c'))
      (Gate.endpoint (panel c') D d₁.1 i) (Gate.color d₁.1 i)
  small : ∀ j < Gate.tests d₀.1,
    (Gate.trial d₀.1 j).2.1 < Gate.size d₀.1 ∧ (Gate.trial d₀.1 j).2.2 < Gate.size d₀.1
  stable : ∀ j < Gate.tests d₀.1, ∃ Ψ : Prop, ∀ ⦃c' d₁ D mask⦄,
    WindowAt K W ι χ m c c' d₀ d₁ D → Gate.Settled (panel c') D mask →
      (Gate.denied (panel c') D d₁.1 j ↔ Ψ)

theorem Clear.blank (c : Canvas F) : Clear K W ι χ m c (Marks.blank c) :=
  ⟨fun _ _ _ _ _ p => (Nat.not_lt_zero _ p).elim,fun _ p => (Nat.not_lt_zero _ p).elim,
    fun _ p => (Nat.not_lt_zero _ p).elim⟩

theorem WindowAt.of_stride (u : WindowAt K W ι χ m c' c'' d₁ d₂ D)
    (f : Stride m c d₀ c' d₁ p₀ q₀) : WindowAt K W ι χ m c c'' d₀ d₂ D := by
  obtain ⟨⟨p,q,v⟩,y⟩ := u
  exact ⟨⟨_,_,f.trans v⟩,y⟩

theorem Clear.keep (u : Clear K W ι χ m c d₀) (f : Flow m c c' p₀ q₀) :
    Clear K W ι χ m c' d₀ := by
  refine ⟨fun _ _ _ w => u.ready (w.of_stride (.keep f)),u.small,?_⟩
  intro j h
  obtain ⟨Ψ,y⟩ := u.stable j h
  exact ⟨Ψ,fun _ _ _ _ w => y (w.of_stride (.keep f))⟩

theorem WindowAt.refl (y : Printed K W ι χ m (mass c) (notes c) D)
    (s : Gate.sources (panel c) ≤ mass c) : WindowAt K W ι χ m c c d₀ d₀ D :=
  ⟨⟨0,0,.refl s⟩,y⟩

theorem Clear.use (u : Clear K W ι χ m c d₀) (y : Printed K W ι χ m (mass c) (notes c) D)
    (s : Gate.sources (panel c) ≤ mass c) : Gate.Ready (panel c) D d₀.1 :=
  ⟨u.ready (WindowAt.refl y s),u.small⟩

end NR15.Root.Marks
