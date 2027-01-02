import NR15.Flag.RatesPlan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil.Pinnacle.Express

open Matrix Finset Front Branched NR53.Repair.Actual.Forest Observed
open NR15 NR15.Root NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {δ : ℝ} {n d p N H R h t T b k Q₁ Q₂ W : ℕ}


namespace Ledger
namespace Plan
variable (a : Plan n d N H R T b W)
include a

theorem load :
    (Bar.charge (36*N) (6*H) 0:ℝ) ≤ 200000000*core N H R b k Q₁ Q₂ := by
  unfold Bar.charge core
  push_cast
  calc
   _ ≤ 100000 * (36*(N:ℝ)) * (37*(H:ℝ)^2) * L N^2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by nlinarith [a.height2]) (by positivity)) (by positivity)
   _ = 133200000 * (L N^2 * ((N:ℝ)*H^2)) := by ring
   _ ≤ _ := mul_le_mul (by norm_num)
     (mul_le_mul_of_nonneg_left a.H_size (by positivity)) (by positivity) (by norm_num)

theorem charge :
    Release.time N H ≤ 300000*core N H R b k Q₁ Q₂ := by
  have l := logarithm (N:=N) (m:=N) (by omega)
  unfold Release.time Bar.charge core
  push_cast
  calc
   _ ≤ 100000 * (N:ℝ) * (3*(H:ℝ)^2) * L N^2 := by
      gcongr
      nlinarith [a.height2]
   _ = 300000 * (L N^2 * ((N:ℝ)*H^2)) := by ring
   _ ≤ _ := mul_le_mul_of_nonneg_left
     (mul_le_mul_of_nonneg_left a.H_size (by positivity)) (by norm_num)

theorem panel :
    panelTime (2*N) H ≤ 12*core N H R b k Q₁ Q₂ := by
  calc
    panelTime (2*N) H ≤ (3*(H:ℝ)^2)*(4*(N:ℝ)*L N) := by
      unfold panelTime
      refine mul_le_mul ?_ a.merge (by unfold Merge.price; positivity) (by positivity)
      push_cast
      nlinarith [a.height2]
    _ = 12*((N:ℝ)*H^2*L N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a.series (by norm_num)

theorem board :
    Sparse.areaCost n d ≤ size N H R b k Q₁ Q₂ :=
  (mul_le_mul a.width a.rank (by positivity) (by positivity)).trans a.H_size

theorem steps :
    Pencil.turnCost n (6*H*(6*H)) ≤ 37*size N H R b k Q₁ Q₂ := by
  unfold Pencil.turnCost
  push_cast
  calc
    _ ≤ 37*(H:ℝ)^2 * N :=
      mul_le_mul (by nlinarith [a.height2]) a.width (by positivity) (by positivity)
    _ = 37*((N:ℝ)*H^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left a.H_size (by norm_num)

theorem lower :
    lowerCost n d T ≤ 56*size N H R b k Q₁ Q₂ := by
  unfold lowerCost Pencil.turnCost
  push_cast
  calc
    _ ≤ 7*(R:ℝ)^2 * (8*(H:ℝ)^2 * N) :=
      mul_le_mul (by linarith [a.radius2,a.time])
        (mul_le_mul (by linarith [a.rank,a.T_le]) a.width (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ = 56*((N:ℝ)*H^2*R^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left root_le (by norm_num)
end Plan
end Ledger
end NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
