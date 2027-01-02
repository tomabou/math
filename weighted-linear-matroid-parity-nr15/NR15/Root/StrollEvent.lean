import NR15.Root.StrollAct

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

structure Ring (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (v : Desk F) (a b : Place I F) (Q : Finset I)
    (x : I) (s : Stack) (l : List I) : Prop where
  stars : a.S = b.S ∪ Q
  fits : Fits K h b.S U W b.V b.e Q
  line : ArmLine h ρ Q x l ι χ v.1.2 s v.2.1
  marks : b.d = Marks.add b.c v.2.1 (ι x) s a.d

structure Event (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (v : Desk F) (a b : Place I F) (p q : ℕ) : Prop
    extends Motion h χ v.1.2 a b p q where
  dry : (spent a.c).card + touched a.c ≤ (spent b.c).card
  pos : 0 < p
  info : p = (peek v a.c).1.1 ∧ q = (peek v a.c).2.2
  form : (a.S = b.S ∧ a.d = b.d) ∨ ∃ Q x s l, Ring K h ρ ι χ U W v a b Q x s l

inductive March (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) (ι : I → ℕ) (χ : I → Bool)
    (U W : Finset I) (N : ℕ) (permit : ℕ → Finset I → Prop)
    (v : Desk F) : Place I F → Place I F → ℕ → ℕ → Prop where
  | idle {a : Place I F} (ok : Good K h ρ ι χ U W N permit v a) : March K h ρ ι χ U W N permit v a a 0 0
  | more {a b c : Place I F} {p q r s : ℕ} (ok : Good K h ρ ι χ U W N permit v a)
      (step : Event K h ρ ι χ U W v a b p q)
      (tail : March K h ρ ι χ U W N permit v b c r s) :
      March K h ρ ι χ U W N permit v a c (p+r) (q+s)

variable (β : March K h ρ ι χ U W N permit v a b₀ p₀ q₀)
include β
theorem March.start : Good K h ρ ι χ U W N permit v a := by
  cases β with
  | idle b | more b => exact b
theorem March.stop : Good K h ρ ι χ U W N permit v b₀ := by
  induction β with
  | idle b => exact b
  | more _ _ _ ih => exact ih
theorem March.motion : Motion h χ v.1.2 a b₀ p₀ q₀ := by
  induction β with
  | idle b => exact .refl _ _ b.rack.packed.layout.short
  | more _ d _ ih => exact d.toMotion.trans ih
theorem March.trans (d : March K h ρ ι χ U W N permit v b₀ a₁' p₁ q₁) :
    March K h ρ ι χ U W N permit v a a₁' (p₀+p₁) (q₀+q₁) := by
  induction β with
  | idle => simpa
  | more u v _ ih =>
    rw [add_assoc,add_assoc]
    exact .more u v (ih d)

end NR15.Root.Stroll
