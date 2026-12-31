import NR53.FastProduct

/-! Integral trilinear formula with equal row and contraction dimensions and a separate output width. -/
set_option autoImplicit false
namespace NR53
open Finset

structure Oblong (F : Type) [Field F] (q h R : ℕ) where
  left : Fin R → Pos q q → F
  right : Fin R → Pos q h → F
  out : Fin R → Pos q h → F
  identity : ∀ x y z, (∑ l, left l x * right l y * out l z) =
    if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

namespace Oblong
variable {F : Type} [Field F] {q h R : ℕ} (f : Oblong F q h R)

open Formula

theorem contraction (X : Pos q q → F) (Y : Pos q h → F) (z : Pos q h) :
    ∑ l, linear (f.left l) X * linear (f.right l) Y * f.out l z =
      ∑ k, X (z.1,k) * Y (k,z.2) := by
  calc
    _ = ∑ x, ∑ y, (∑ l, f.left l x * f.right l y * f.out l z) * (X x * Y y) := by
      simp only [linear,mul_sum,sum_mul]
      rw [sum_comm, sum_comm (s := (univ : Finset (Pos q q)))]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro l _
      ring
    _ = _ := by
      simp only [f.identity,ite_mul,one_mul,zero_mul,Fintype.sum_prod_type]
      simp [ite_and,Finset.sum_ite_irrel]
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp
      · intro j _ ne
        simp [Ne.symm ne]

def output (l i j : ℕ) : F :=
  ∑ z : Pos q h, if i = z.1.val then
    (if j = z.2.val then coeff f.out l z else 0) else 0

@[simp] theorem output_fin (l : Fin R) (i : Fin q) (j : Fin h) :
    f.output l.val i.val j.val = f.out l (i,j) := by
  simp [output,Fintype.sum_prod_type,Fin.val_inj]

variable [DecidableEq F] {X : Type}

theorem output_fixed {l i j : X → ℕ} (hl : Fixed F l) (hi : Fixed F i) (hj : Fixed F j) :
    Fixed F (fun t => f.output (l t) (i t) (j t)) := by
  apply Fixed.unroll univ (a := fun z t => if i t = z.1.val then
    (if j t = z.2.val then coeff f.out (l t) z else 0) else 0)
  intro z _
  exact Fixed.by_test (hi.eq (.num z.1.val))
    (Fixed.by_test (hj.eq (.num z.2.val)) (coeff_fixed f.out z hl) (.lit 0)) (.lit 0)

end Oblong
end NR53
