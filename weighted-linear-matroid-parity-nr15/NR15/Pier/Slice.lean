import NR15.Pier.Press
import NR15.Regrade.Start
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
variable (t : Digit.Stage F) (j : ℕ)
def reach := (wide t * threshold t j) / high t + 2
def gate := wide t * threshold t j

theorem stretch_bound : 2*(wide t*threshold t j) ≤ 2*high t*reach t j := by
  have d := Nat.mod_lt (wide t*threshold t j) (high_pos t)
  have v := Nat.mod_add_div (wide t*threshold t j) (high t)
  rw [reach,mul_assoc 2,mul_add,mul_two]
  omega

theorem reach_bound : high t * reach t j ≤ wide t * (threshold t j+2) := by
  rw [reach,mul_add,mul_add]
  exact Nat.add_le_add (Nat.mul_div_le _ _) (Nat.mul_le_mul_right _ (high_le t))

theorem threshold_pos : 1 ≤ threshold t j :=
  (h₀_pos t).trans (Nat.le_add_right _ _)

theorem low : 3 ≤ threshold t (j+1) := by
  have a : 1 ≤ Nat.sqrt t.rows := Nat.le_sqrt.mpr (by have := t.bounds;omega)
  unfold threshold h₀ Study.radius
  omega

theorem dimensions (s : Digit.Frame F) (r : j+1 ≤ maxClock t) (n : ℕ) :
    Regrade.Bound (scale t s (j+1)) n (Digit.height s) (reach t (j+1)) (batch t) := by
  have h := low t j
  have z := radius_le t r
  have v := (Nat.mul_le_mul_left (wide t) h)
  have e := high_le t
  have g := high_pos t
  have k : 1048576 ≤ high t := by unfold Root.High.high;omega
  refine ⟨⟨show 2 ≤ reach t (j+1) by unfold reach;exact Nat.le_add_left .. ,
    show 2 ≤ batch t by unfold Glide.batch;omega,
    g.trans e,g,?_,?_⟩,rfl,?_,?_⟩
  · rw [show (scale t s (j+1)).2.2 = 2 * (wide t*threshold t (j+1)) from mul_assoc ..]
    exact stretch_bound t (j+1)
  · change 2*wide t*threshold t (j+1) ≤ wide t*batch t
    rw [mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ (by unfold Glide.batch;omega)
  · change 2*wide t+4*high t ≤ 2*wide t*threshold t (j+1)
    rw [mul_assoc]
    omega
  change 8 ≤ 2*wide t*threshold t (j+1)
  rw [mul_assoc]
  omega


end NR15.Pier
