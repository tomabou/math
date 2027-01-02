import NR15.Pier.Home
import NR15.Bar.Span
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pier

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
  {a₀ : Body F} {r p : ℕ} {J K : Selection p} {S T : Selection r}

open NR15.Root.High.Glide

theorem resources (t : Digit.Stage F) (j : ℕ) (u : j ≤ maxClock t)
    {s : Digit.Frame F} (a : Digit.Stored t.array.matrix t.charge (t.read s) s) :
    Bar.Room (Digit.width s) (Digit.height s) (threshold t j) (life t j) (buffer t) (batch t) := by
  have w := (wide_total t).trans (buffer_N t)
  have n : Digit.width s ≤ 2*(t.pairs+t.rows) := a.span
  have d : Digit.height s ≤ 2*t.rows := a.rows
  have y := (width_floor t).trans (buffer_N t)
  have r := batch_lo t
  have z := radius_le t u
  have l := threshold_pos t j
  have f : life t j ≤ 16*threshold t j := min_le_left _ _
  unfold Root.High.wide at w
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  unfold Glide.batch
  omega

theorem cover (t : Digit.Stage F) (j : ℕ) :
    2*wide t*life t j ≤ 16*(2*wide t*threshold t j) := by
  rw [mul_assoc,mul_assoc 2,mul_left_comm 16 2]
  exact Nat.mul_le_mul_left _ (reach_cut t j)

end NR15.Pier
