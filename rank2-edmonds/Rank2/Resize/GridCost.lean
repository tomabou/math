import Rank2.Resize.Cost
import Rank2.Resize.Grid

/-! Fully charged front and ternary core. The concrete seven-product
instance is included, without the need to search for a fast formula. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Resize
open UniformMM RightBasis
variable {n p m C : ℕ} {B : Config} {D E s t : ℝ}

def search (s : ℝ) (d : ℕ) := (3:ℝ)^d * (width d:ℝ)^s

theorem search_one (hs : 0 ≤ s) (d : ℕ) : 1 ≤ search s d := by
  have hw : (1:ℝ) ≤ (width d:ℝ)^s := by
    simpa using width_power hs d
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hw

def gridTime (s : ℝ) (n p m : ℕ) := front s n p m + search s (size n p m)

theorem gridBill_bound (hD : 0 < D) (hs : 0 ≤ s) (h : s ≤ t) (d : ℕ) :
    gridBill D s d ≤ (D*9^s+4) * search t d := by
  have ht := (core_extent hs d).trans
    (mul_le_mul_of_nonneg_left (width_power h d) (by positivity))
  have hw := mul_le_mul_of_nonneg_left ht (show 0 ≤ D * 3^d by positivity)
  have hh := search_one (hs.trans h) d
  unfold gridBill search at *
  linarith only [hw,hh]

theorem Valid.grid (hv : Valid B C D E s) (h : s ≤ t) :
    ∃ A : ℝ, 0 < A ∧ Verified (Resize.grid B) true (fun n p m => A*gridTime t n p m) := by
  have hf := grid_rated (UniformGrid.of_elimination hv.two hv.pos hv.pivots)
  have hp := UniformGrid.cost_pos hv.pos s
  have hl := hv.two
  have hA : 0 < UniformGrid.cost D s * 9^s+4 := by positivity
  exact ⟨_,add_pos hA hv.factor_pos,hv.pay hf hA (G:=search t)
    (gridBill_bound hp (by linarith) h) (fun _ => by unfold search;positivity) h⟩

theorem grid_seven :
    ∃ A : ℝ, 0 < A ∧ Verified (grid UniformExtension.blocks) true
      (fun n p m => A * gridTime (281/100) n p m) := by
  obtain ⟨_,_,hm⟩ := UniformElim.strassen_mm
  obtain ⟨_,_,hv⟩ := valid (by norm_num) hm
  exact hv.grid le_rfl

end Rank2.Resize

