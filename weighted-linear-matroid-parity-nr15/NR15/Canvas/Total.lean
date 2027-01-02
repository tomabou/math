import NR15.Canvas.Products
import NR15.Canvas.Cells
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Canvas

open NR53 NR53.Nested NR53.Nested.Grove Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ}
variable {H : ι → ℕ}

def solveCost (w : Grove) (h : ℕ) (s : ℝ) :=
  (w.mass:ℝ) * w.breadth +
    (reach w h : ℝ)^(s-1) * (w.mass * ((logFactor w.width:ℝ)+1)) + w.overhead

theorem products (u : Short w h) (g : 2 ≤ s) :
    ∑ t ∈ range w.roots.1, wideTime s (w.piece t).d (w.piece t).d ≤
    (reach w h : ℝ)^(s-1) * (w.mass * ((logFactor w.width:ℝ)+1)) := by
  have f : (∑ t ∈ range w.roots.1, ((w.piece t).d:ℝ)) ≤
      w.mass * ((logFactor w.width:ℝ)+1) := by exact_mod_cast u.toSound.degrees
  refine le_trans ?_ (mul_le_mul_of_nonneg_left f (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro t m
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
    (Nat.cast_le.mpr (u.degree (mem_range.mp m))) (by linarith)) (by positivity)

theorem total (u : Short w h) (g : 2 ≤ s) :
    ∑ t ∈ range w.roots.1, pieceCost s w t ≤ solveCost w h s := by
  unfold pieceCost price solveCost
  rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,card_range]
  refine add_le_add (add_le_add (charges w) (products u g)) ?_
  rw [overhead]
  have t := roots_le w
  exact mul_le_mul ((Nat.cast_le.mpr t).trans (le_add_of_nonneg_right zero_le_one))
    (add_le_add_left (le_add_of_nonneg_left (Nat.cast_nonneg _)) _) (by positivity) (by positivity)

theorem small (w : Grove) (h : ℕ) (s : ℝ) : w.overhead ≤ solveCost w h s :=
  le_add_of_nonneg_left (by positivity)


end NR15.Canvas
