import NR15.Root.MarksNext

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
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}



variable {A₀ A₁ A₂ T Z : Finset I} {l₀ : I} {k₀ : I → I}

open scoped Classical
def height (h : I → I) (Q : Finset I) :=
  if ∃ x, UnitStar h x Q then 1 else Nat.log 2 Q.card + 2

theorem height_pos : 0 < height h Q := by unfold height;split <;> omega
theorem height_star (u : UnitStar h x Q) : height h Q = 1 :=
  ite_eq_left ⟨x,u⟩
theorem height_le (p : Q.card ≤ n) : height h Q ≤ logFactor n + 2 := by
  unfold height logFactor
  have d := Nat.log_mono_right (b:=2) (p.trans (Nat.le_add_right _ 2))
  split <;> omega

theorem height_drop (u : ¬ ∃ x, UnitStar h x Q)
    (w : Simple k₀ (Q.card/2) T) (s : T.Nonempty) :
    height k₀ T + 1 ≤ height h Q := by
  have b := card_pos.mpr s
  have y : (¬ ∃ x, UnitStar k₀ x T) → T.card*2 ≤ Q.card := by
    intro n
    exact Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mp (w.resolve_right n)
  unfold height
  rw [ite_eq_right u]
  split
  · omega
  next p =>
    have z := Nat.log_mono_right (b:=2) (y p)
    rw [Nat.log_mul_base (by decide) b.ne'] at z
    omega

def level (h : I → I) (V : Finset ℕ) (e : ℕ → Role I F) (x : I) :=
  V.sup fun i => if x ∈ (e i).area then height h (e i).area else 0

def value (h : I → I) (V : Finset ℕ) (e : ℕ → Role I F) (S : Finset I) :=
  ∑ x ∈ S, level h V e x

end NR15.Root.Decay
