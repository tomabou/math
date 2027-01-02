import NR15.Flag.RatesBase
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

open Matrix Finset Front Branched NR53.Repair.Actual.Forest Observed
open NR15 NR15.Root NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {n d p N H R h t T b k Q₁ Q₂ W : ℕ}


namespace Ledger
theorem core_le :
    size N H R b k Q₁ Q₂ ≤ core N H R b k Q₁ Q₂ :=
  le_mul_of_one_le_left (by unfold size; positivity) (rich2 _)
theorem root_le :
    (N:ℝ)*H^2*R^2 ≤ size N H R b k Q₁ Q₂ :=
  le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
theorem mid_le :
    (N:ℝ)*b*k ≤ size N H R b k Q₁ Q₂ := by
  unfold size; exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
theorem cover {X Y : ℝ} (dt : 0 < δ) (x : X ≤ Y * size N H R b k Q₁ Q₂)
    (y : Y ≤ 100000000000) : X ≤ tax δ N H R b k Q₁ Q₂ :=
  fund dt <| x.trans <| mul_le_mul y core_le (by unfold size; positivity) (by norm_num)
theorem cover₂ {X Y : ℝ} (dt : 0 < δ) (x : X ≤ Y * core N H R b k Q₁ Q₂)
    (y : Y ≤ 100000000000) : X ≤ tax δ N H R b k Q₁ Q₂ :=
  fund dt <| x.trans <| mul_le_mul_of_nonneg_right y (by unfold core L size; positivity)

namespace Plan
variable (a : Plan n d N H R T b W)
include a

theorem R_le : (R:ℝ) ≤ H := by exact_mod_cast a.small
theorem R_big : (R:ℝ) ≤ (R:ℝ)^2 := by nlinarith [a.radius]
theorem H_big : (H:ℝ) ≤ (H:ℝ)^2 := by nlinarith [a.height]
theorem T_le : (T:ℝ) ≤ (H:ℝ)^2 :=
  a.time.trans <| pow_le_pow_left₀ (by positivity) a.R_le _
theorem N_one : 1 ≤ (N:ℝ) := by linarith [a.width,Nat.cast_nonneg (α:=ℝ) n]
theorem n_le : (n:ℝ) ≤ N := by linarith [a.width]
theorem d_le : (d:ℝ) ≤ (H:ℝ)^2 := by linarith [a.rank]
theorem radius2 : 1 ≤ (R:ℝ)^2 := one_le_pow₀ a.radius
theorem height2 : 1 ≤ (H:ℝ)^2 := one_le_pow₀ a.height
theorem H_root : (N:ℝ)*H^2 ≤ (N:ℝ)*H^2*R^2 :=
  le_mul_of_one_le_right (by positivity) a.radius2
theorem H_size : (N:ℝ)*H^2 ≤ size N H R b k Q₁ Q₂ := a.H_root.trans root_le
theorem N_size : (N:ℝ) ≤ size N H R b k Q₁ Q₂ :=
  (le_mul_of_one_le_right (by positivity) a.height2).trans a.H_size
theorem R_size : (N:ℝ)*R^2 ≤ size N H R b k Q₁ Q₂ :=
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) a.height2)
    (by positivity)).trans root_le
theorem H_load : (H:ℝ)^2 ≤ size N H R b k Q₁ Q₂ := a.room.trans a.N_size
theorem one_size : 1 ≤ size N H R b k Q₁ Q₂ := a.N_one.trans a.N_size
theorem tall : n + 1 ≤ N := by exact_mod_cast a.width
theorem span (h : 1 ≤ b) : W ≤ 36*N := by
  have u : (W:ℝ) ≤ 36*N := by
    have p : 0 < (b:ℝ) := by exact_mod_cast h
    have hp : 1 ≤ (b:ℝ) := Nat.one_le_cast.mpr h
    have z : W + 1 ≤ 3*(N:ℝ) := by
      apply le_of_mul_le_mul_right _ p
      refine le_trans ?_ a.bound
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith [a.N_one]
  exact_mod_cast u
theorem merge : Merge.price (2*N) ≤ 4*(N:ℝ)*L N := by
  unfold Merge.price
  push_cast
  apply mul_le_mul _ (logarithm (by omega)) (by positivity) (by positivity)
  linarith [a.N_one]
theorem series : (N:ℝ)*H^2*L N ≤ core N H R b k Q₁ Q₂ := by
  rw [mul_comm]
  exact mul_le_mul (by nlinarith [rich N]) a.H_size (by positivity) (by positivity)
theorem provision : Refit.setup N H ≤ 8*core N H R b k Q₁ Q₂ := by
  calc
    Refit.setup N H ≤ (2*(H:ℝ)^2)*(4*(N:ℝ)*L N) := by
      unfold Refit.setup
      refine mul_le_mul ?_ a.merge (by unfold Merge.price; positivity) (by positivity)
      push_cast
      nlinarith [a.height2]
    _ = 8*((N:ℝ)*H^2*L N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a.series (by norm_num)
end Plan
end Ledger
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
