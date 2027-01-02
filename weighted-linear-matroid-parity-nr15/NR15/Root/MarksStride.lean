import NR15.Root.MarksRecent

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

def darkEnds (d₀ : Diary F) :=
  (range (Gate.size d₀.1)).filter fun i => Gate.color d₀.1 i = true

structure Stride (m : ℕ) (c : Canvas F) (d₀ : Diary F)
    (c' : Canvas F) (d₁ : Diary F) (p q : ℕ) : Prop where
  flow : Flow m c c' p q
  past : Past d₀ d₁
  size : Gate.size d₁.1 ≤ Gate.size d₀.1 + p
  black : (darkEnds d₁).card ≤ (darkEnds d₀).card + q
  count : Gate.tests d₁.1 ≤ Gate.tests d₀.1 + p

theorem Stride.refl (d : Gate.sources (panel c) ≤ mass c) :
    Stride m c d₀ c d₀ 0 0 :=
  ⟨.refl d,.refl _,le_rfl,le_rfl,le_rfl⟩

theorem Stride.trans (u : Stride m c d₀ c' d₁ p₀ q₀) (w : Stride m c' d₁ c'' d₂ p₁ q₁) :
    Stride m c d₀ c'' d₂ (p₀+p₁) (q₀+q₁) :=
  ⟨u.flow.trans w.flow,u.past.trans w.past,
    by have := u.size;have := w.size;omega,
    by have := u.black;have := w.black;omega,
    by have := u.count;have := w.count;omega⟩

theorem Stride.keep (w : Flow m c c' p₀ q₀) : Stride m c d₀ c' d₀ p₀ q₀ :=
  ⟨w,.refl _,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _⟩

theorem Past.darker (u : Past d₀ d₁) :
    (darkEnds d₁).card ≤ (darkEnds d₀).card +
      ((recent d₀ d₁).filter (Gate.color d₁.1 · = true)).card := by
  apply le_trans _ (card_union_le ..)
  refine card_le_card ?_
  intro i h
  obtain ⟨n,b⟩ := mem_filter.mp h
  by_cases p : i < Gate.size d₀.1
  · rw [Gate.color,u.names _ p] at b
    exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr p,b⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨not_lt.mp p,mem_range.mp n⟩,b⟩)

theorem terminals (a : ArmLine h ρ Q x l ι χ m s paint) (b : s.1+1 = Q.card)
    (w : Flow m c c' Q.card (rich h χ Q).card) :
    Stride m c d₀ c' (add c' paint (ι x) s d₀) Q.card (rich h χ Q).card := by
  refine ⟨w,past,Nat.add_le_add_left b.le _,
    (Past.darker past).trans (Nat.add_le_add_left ((recent_black a).trans dark_le) _),
    Nat.add_le_add_left ((Nat.le_succ _).trans b.le) _⟩

end NR15.Root.Marks
