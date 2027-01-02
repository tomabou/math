import NR15.Root.Exponent

/-! The three interpolation regions of WE6. The final estimate
also covers the first success crossing the changeover threshold. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Root.Short
open OAI.LinearAlgebra.MatrixExponent.Rectangle
variable {g q p : ℝ}

theorem origin : Chart 0 (1/2) 2 := by
  constructor <;> norm_num [U,benchmark,mu,ell,min_def,max_def]
theorem base : Chart (1/8) (1/2) (33/16) := by
  constructor <;> norm_num [U,benchmark,mu,ell,min_def,max_def]
theorem kink : Chart (1/8) (9/16) (33/16) := by
  constructor <;> norm_num [U,benchmark,mu,ell,min_def,max_def]
theorem peak : Chart (1/8) (2/3) (13/6) := by
  constructor <;> norm_num [U,benchmark,mu,ell,min_def,max_def]
theorem last : Chart (1/5) (1/2) (21/10) := by
  constructor <;> norm_num [U,benchmark,mu,ell,min_def,max_def]

theorem light (g₀ : 0 ≤ g) (g₁ : g ≤ 1/8) (q₀ : 1/2 ≤ q)
    (q₁ : q ≤ 1/2+4*g/3) : Chart g q (price g q) := by
  by_cases h : q ≤ 1/2 + g/2
  · rw [price,max_eq_left (by linarith : 3/2+q ≤ 2+g/2)]
    let a := 1-8*g
    let c := 16*(q-1/2)
    let b := 8*g-c
    have t := origin.mix base kink
      (show 0 ≤ a by unfold a; linarith) (show 0 ≤ b by unfold b c; linarith)
      (show 0 ≤ c by unfold c; linarith) (by unfold a b; ring)
    convert t using 1 <;> unfold blend a b c <;> ring
  rw [price,max_eq_right (by linarith : 2+g/2 ≤ 3/2+q)]
  let a := 1-8*g
  let c := 48/5*(q-1/2-g/2)
  let b := 8*g-c
  have t := origin.mix kink peak
    (show 0 ≤ a by unfold a; linarith) (show 0 ≤ b by unfold b c; linarith)
    (show 0 ≤ c by unfold c; linarith) (by unfold a b; ring)
  convert t using 1 <;> unfold blend a b c <;> ring

theorem medium (g₀ : 0 ≤ g) (g₁ : g ≤ 1/5) : Chart g (1/2) (2+g/2) := by
  have t := origin.mix last last
    (show 0 ≤ 1-5*g by linarith) (show 0 ≤ 5*g by linarith)
    (le_refl (0:ℝ)) (by ring)
  convert t using 1 <;> unfold blend <;> ring

theorem full (g₀ : 0 ≤ g) (g₁ : g ≤ 1/8) (q₀ : 1/2+4*g/3 ≤ q) (q₁ : q ≤ 1) :
    U 1 1 q ≤ (3/2+q)-g := by
  have a : 0 < q := by linarith
  rw [U,min_self,ite_eq_left q₁,benchmark,max_eq_left (by linarith)]
  rw [← le_sub_iff_add_le' ,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left g₁ (show 0 ≤ q-1/2 by linarith)]

end NR15.Root.Short
