import GMP.Panels.PfPrincipal

/-!
# Replacing one row of a simultaneous binary congruence
-/

namespace GMP.Panels.Pf

open GMP.Graphic GMP.Search.Physical UMP.HI UMP.HI.Config UMP.HI.Reverse UMP.Frozen Finset Matrix
open UMP.HI.Face.Stair.Direct

variable {V I J : Type} {t : State V Bit} {base : V → Bool} {x y : V}

variable [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def lay (C : Matrix I V Bit) (i : I) (x : V) :=
  Matrix.of fun j y => if j = i then atom x y else C j y

def pull (t : State V Bit) (C : Matrix I V Bit) := C * contact t * C.transpose

theorem weight (C : Matrix I V Bit) (i : I) (f : I → V) :
    ∑ x, C i x * (∏ j, lay C i x j (f j)) = ∏ i, C i (f i) := by
  rw [sum_eq_single_of_mem (f i) (mem_univ _) ]
  · rw [← mul_prod_erase _ (fun j => C j (f j)) (mem_univ i)]
    congr 1
    rw [← mul_prod_erase _ (fun j => lay C i (f i) j (f j)) (mem_univ i)]
    have one : lay C i (f i) i (f i) = 1 := by simp [lay,atom]
    rw [one,one_mul]
    apply prod_congr rfl
    intro j m
    exact ite_eq_right (mem_erase.mp m).1
  · intro x _ ne
    have zero : lay C i x i (f i) = 0 := by simp [lay,atom,ne]
    rw [prod_eq_zero (mem_univ i) zero,mul_zero]

theorem substitute (t : State V Bit) (C : Matrix I V Bit) (i : I) :
    (pull t C).det = ∑ x, C i x * (pull t (lay C i x)).det := by
  simp only [pull,expand_symmetric _ _ (transpose t),mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  rw [← weight C i f,sum_mul]
  exact sum_congr rfl fun x _ => mul_assoc _ _ _

omit [Fintype I] [DecidableEq I] in
theorem singleton {f : I → V} {C : Matrix I V Bit} (h : ∀ i x, C i x = atom (f i) x)
    (t : State V Bit) : pull t C = (contact t).submatrix f f := by
  ext i j
  simp [pull,mul_apply,transpose_apply,h,atom]

end GMP.Panels.Pf
