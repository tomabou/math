import NR15.Exception.Fund

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Exception.Kernel

open NR53 NR15.Compact NR15.Scatter Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M i j e : ℕ}
  {A B X Y V : Grid F} {p : Mem ℕ} {D : Directory}
  {ι : Type*} {S U : ι → ℝ} {δ : ℝ}
  {r₀ l₀ N₀ H₀ b₀ k₀ s₀ t₀ : ι → ℕ} {p₀ : ι → Mem ℕ}
  {A₀ X₀ Y₀ : ι → Grid F} {D₀ : ι → Directory}


def work (r s : ℕ) : ℕ := (r+1)*(s+1)

theorem work_pos (r s : ℕ) : 1 ≤ work r s := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
theorem first_le (r s : ℕ) : r+1 ≤ work r s := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
theorem second_le (r s : ℕ) : s+1 ≤ work r s := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem rect_cost {T : ℝ} (h : (work r l:ℝ) ≤ T) :
    (r:ℝ) ≤ T ∧ (l:ℝ) ≤ T ∧ (r:ℝ)*l ≤ T := by
  refine ⟨le_trans ?_ h,le_trans ?_ h,le_trans ?_ h⟩
  · exact Nat.cast_le.mpr ((Nat.le_succ r).trans (first_le r l))
  · exact Nat.cast_le.mpr ((Nat.le_succ l).trans (second_le r l))
  · exact_mod_cast (Nat.mul_le_mul (Nat.le_succ r) (Nat.le_succ l))

theorem work_mono (h : i ≤ r) (w : j ≤ s) : work i j ≤ work r s :=
  Nat.mul_le_mul (Nat.succ_le_succ h) (Nat.succ_le_succ w)

namespace Bounds

variable (z : Bounds N H b k r l s)
include z

theorem side : b ≤ N := z.limit_scale.trans z.cap

theorem row_width : r*b ≤ 2*N := by
  apply Nat.le_of_mul_le_mul_right _ z.pos
  rw [Nat.mul_assoc]
  exact z.room

theorem row_size : r ≤ 2*N := (Nat.le_mul_of_pos_right _ z.pos).trans z.row_width

theorem volume : N ≤ N*b*k := (Nat.le_mul_of_pos_right N z.pos).trans (Nat.le_mul_of_pos_right _ z.marks)

theorem single : work r s ≤ 21*N := by
  have w : s+1 ≤ 7*b := by have := z.steps; have := z.pos; omega
  calc
    _ ≤ (r+1)*(7*b) := Nat.mul_le_mul_left _ w
    _ = 7*(r*b + b) := by ring
    _ ≤ 7*(2*N+N) := Nat.mul_le_mul_left _ (Nat.add_le_add z.row_width z.side)
    _ = _ := by ring

theorem pool_eq : pool N b k = 1000*(N*b*k) := by unfold pool; ring

theorem allocated : work r s ≤ pool N b k := by
  rw [z.pool_eq]
  exact z.single.trans (Nat.mul_le_mul (by decide) z.volume)

theorem loop : s * work r s ≤ pool N b k := by
  calc
    _ ≤ 6*b*(21*N) := Nat.mul_le_mul z.steps z.single
    _ = 126*(N*b) := by ring
    _ ≤ _ := by rw [z.pool_eq]; exact Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right _ z.marks)

theorem table : work s s ≤ pool N b k := by
  have w : s+1 ≤ 7*b := by have := z.steps; have := z.pos; omega
  calc
    _ ≤ (7*b)*(7*b) := Nat.mul_le_mul w w
    _ = 49*(b*b) := by ring
    _ ≤ _ := by rw [z.pool_eq]; exact Nat.mul_le_mul (by decide) (z.square.trans z.volume)

theorem gather : work s l ≤ pool N b k := by
  have w : s+1 ≤ 7*b := by have := z.steps; have := z.pos; omega
  have e : l+1 ≤ 2*N := by have := z.cols; have := z.positive; omega
  calc
    _ ≤ 7*b*(2*N) := Nat.mul_le_mul w e
    _ = 14*(N*b) := by ring
    _ ≤ _ := by rw [z.pool_eq]; exact Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right _ z.marks)

theorem output : work r l ≤ pool N b k := by
  rw [z.pool_eq,work]
  have a := z.area
  have c := z.cols
  have f := z.positive
  have y := z.row_size
  have w := z.volume
  have v := Nat.le_mul_of_pos_right (N*b) z.marks
  rw [add_mul,mul_add,one_mul,mul_one]
  rw [mul_assoc] at a
  omega

end Bounds


end NR15.Exception.Kernel
