import NR15.Boot.Base
import NR15.Boot.Gate
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Boot

open NR53 NR15.Digit NR15.Flag NR15.Tier.Study Finset
variable {F : Type} [Field F] [DecidableEq F] {t : Stage F} {x : Digit.Frame F} {k n h j : ℕ} {σ δ : ℝ}

open Cost
def liftable (F : Type) [Field F] [DecidableEq F] :=
  ∀ {d : ℕ} {σ μ : ℝ}, Safe d σ μ → Proven F σ → Proven F (beta (d+1)+μ)

theorem lower (v : liftable F) (p : 2 ≤ σ) (x : Proven F (σ+1/8)) : Proven F σ := by
  have e : cutoff 0 = 3/4 := by norm_num [cutoff,cutNum,denom]
  have b := beta_nonrecursive 0
  have u : Safe 0 (σ+1/8) (σ-beta (0+1)) := by
    constructor
    · rw [beta_zero]; linarith
    rw [e,beta_zero]
    linarith
  simpa only [add_sub_cancel] using v u x

theorem square (v : liftable F) : Proven F 2 := by
  have w (n : ℕ) (z : n ≤ 40) : Proven F (7-(n:ℝ)/8) := by
    induction n with
    | zero => simpa using base F
    | succ n ih =>
      have y : (↑(n+1:ℕ):ℝ) ≤ 40 := by exact_mod_cast z
      apply lower v (by linarith)
      rw [Nat.cast_add,Nat.cast_one,show (7:ℝ)-(n+1)/8+1/8 = 7-n/8 by ring]
      exact ih (by omega)
  convert w 40 le_rfl using 1
  norm_num

theorem improve (v : liftable F) {ε : ℝ} (h : 0 < ε) : Proven F (3/2+ε) := by
  apply Cost.improve (P:=Proven F) (fun μ p => (square v).increase (by linarith)) _ h
  intro d μ p e
  apply v _ e
  constructor
  · linarith
  rw [add_sub_cancel_left]
  linarith only [mul_le_mul_of_nonneg_right (cutoff_le d) (show 0 ≤ μ/2 by linarith),p]

theorem solve (v : liftable F) {ε : ℝ} (h : 0 < ε) : Goal F ε :=
  (improve v h).goal h


end NR15.Boot
