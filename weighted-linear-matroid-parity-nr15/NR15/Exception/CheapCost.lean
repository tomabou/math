import NR15.Exception.BatchPrice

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


def expense (r l : ℕ) (A : Grid F) (D : Directory) (t : ℕ) : ℕ :=
  r+1 + cost r A D t * (l+1)

theorem small_fee (r l : ℕ) (A : Grid F) (D : Directory) (t : ℕ) :
    r+1 ≤ expense r l A D t := Nat.le_add_right _ _

theorem total_expense (z : Bounds N H b k r l s) (w : Thin b k r s A D) :
    ∑ t ∈ range s, expense r l A D t ≤ pool N b k := by
  have e : (r+s)*l+(r+s) ≤ 16*(N*b) := by
    have a := z.area
    have u := z.row_size.trans (Nat.le_mul_of_pos_right _ z.pos)
    have p := Nat.mul_le_mul z.steps z.cols
    have v := z.steps.trans (Nat.mul_le_mul_left 6 (Nat.le_mul_of_pos_left b z.positive))
    rw [show 6*b*N = 6*(N*b) by ring] at p
    rw [mul_assoc] at a u
    rw [add_mul]
    omega
  have h : (∑ t ∈ range s, cost r A D t)*(l+1) ≤ 128*(N*b*k) := calc
    _ ≤ 8*(r+s)*k*(l+1) := Nat.mul_le_mul_right _ w.sparse
    _ = 8*((r+s)*l+(r+s))*k := by ring
    _ ≤ 8*(16*(N*b))*k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e)
    _ = _ := by ring
  have g : s*(r+1) ≤ 21*(N*b*k) := calc
    _ ≤ work r s := by rw [work,mul_comm s]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
    _ ≤ _ := z.single.trans (Nat.mul_le_mul_left _ z.volume)
  simp only [expense,sum_add_distrib,sum_const,card_range,smul_eq_mul,← sum_mul,z.pool_eq]
  rw [mul_add,mul_one] at g
  omega


end NR15.Exception.Kernel
