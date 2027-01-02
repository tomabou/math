import NR15.Strand.Floor
import NR15.Strand.Rates
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

variable {X : Type} {src : Meter.Source F n} {goal : Target F X n} {a₀ : Bank.Old F n}
  {b₀ : Bank.New F n} [NeZero n]

theorem load (v : Peak.Fit src goal K a₀ b₀) (g : Enough src.scale)
    (e : Descent.finished src a₀) :
    Balance.load src.scale (deck n b₀.state) ≤ Balance.load src.scale (Meter.system a₀) :=
  Nat.mul_le_mul_left _ (Balance.total_le _ (floor v g e (factor_rate n src.scale)))

theorem time (v : Peak.Fit src goal K a₀ b₀) (g : Enough src.scale)
    (e : Descent.finished src a₀) (i : Fin n) :
    Meter.value (Meter.mark src.scale) (deck n b₀.state) i ≤ src.load a₀ i :=
  floor v g e (mark_rate n src.scale) i


end NR15.Strand
