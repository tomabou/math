import NR53.Formula
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

/-! X.1. Only fixed scalar tables are used. Indices with a data-dependent
value are selected using comparisons, including the output block index. -/
set_option autoImplicit false
namespace NR15.Rect
open NR53 Finset

structure TensorRule (F : Type) [Field F] (q h w R : ℕ) where
  left : Fin R → Pos q h → F
  right : Fin R → Pos h w → F
  out : Fin R → Pos q w → F
  identity : ∀ x y z, (∑ l, left l x * right l y * out l z) =
    if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0

namespace TensorRule
variable {F : Type} [Field F] {q h w R : ℕ} (f : TensorRule F q h w R)

def linear {ι : Type} [Fintype ι] (c x : ι → F) := ∑ a, c a * x a

theorem contraction (X : Pos q h → F) (Y : Pos h w → F) (z : Pos q w) :
    ∑ l, linear (f.left l) X * linear (f.right l) Y * f.out l z =
      ∑ k, X (z.1,k) * Y (k,z.2) := by
  calc
    _ = ∑ x, ∑ y, (∑ l, f.left l x * f.right l y * f.out l z) * (X x * Y y) := by
      simp only [linear,mul_sum,sum_mul]
      rw [sum_comm, sum_comm (s := (univ : Finset (Pos q h)))]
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

def coeff {ι : Type} (c : Fin R → ι → F) (l : ℕ) (x : ι) : F :=
  if h : l < R then c ⟨l,h⟩ x else 0

def output (l i j : ℕ) : F :=
  ∑ z : Pos q w, if i = z.1.val then
    (if j = z.2.val then coeff f.out l z else 0) else 0

@[simp] theorem coeff_fin {ι : Type} (c : Fin R → ι → F) (l : Fin R) :
    coeff c l.val = c l := by
  funext x
  simp [coeff,l.isLt]

@[simp] theorem output_fin (l : Fin R) (i : Fin q) (j : Fin w) :
    f.output l.val i.val j.val = f.out l (i,j) := by
  simp [output,Fintype.sum_prod_type,Fin.val_inj]

variable [DecidableEq F] {X : Type}

theorem coeff_fixed {ι : Type} (c : Fin R → ι → F) (x : ι) {l : X → ℕ}
    (hl : Fixed F l) : Fixed F (fun t => coeff c (l t) x) :=
  Fixed.table (fun i => c i x) hl

theorem output_fixed {l i j : X → ℕ} (hl : Fixed F l) (hi : Fixed F i) (hj : Fixed F j) :
    Fixed F (fun t => f.output (l t) (i t) (j t)) := by
  apply Fixed.unroll univ (a := fun z t => if i t = z.1.val then
    (if j t = z.2.val then coeff f.out (l t) z else 0) else 0)
  intro z _
  exact Fixed.by_test (hi.eq (.num z.1.val))
    (Fixed.by_test (hj.eq (.num z.2.val)) (coeff_fixed f.out z hl) (.lit 0)) (.lit 0)

theorem linear_fixed {ι : Type} [Fintype ι] (c : Fin R → ι → F)
    {l : X → ℕ} (hl : Fixed F l) {g : X → ι → F}
    (hg : ∀ i, Fixed F (fun t => g t i)) :
    Fixed F (fun t => linear (coeff c (l t)) (g t)) := by
  apply Fixed.unroll univ (a := fun i t => coeff c (l t) i * g t i)
  exact fun i _ => (coeff_fixed c i hl).mul (hg i)

end TensorRule
end NR15.Rect
