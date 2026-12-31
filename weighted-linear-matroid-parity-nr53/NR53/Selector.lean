import NR53.Reflexive

/-! Convert one elimination transcript into a left inverse on the
selected columns. Inactive pivot slots produce identically zero columns. -/
set_option autoImplicit false
namespace NR53.Elim
open Matrix Finset
variable {F : Type} [Field F] {n : ℕ} {A : Table F} {X : Grid F}

def pins (F : Type) [Field F] (n : ℕ) (a : Mem ℕ) : Grid F :=
  rectangle n n (fun i j => if i = a j then 1 else 0)

theorem pin_apply (i j : Fin n) :
    block n n (pins F n A.1) i j = if i.val = A.1 j.val then 1 else 0 := by
  simp only [block,of_apply,pins,rectangle_in _ i.isLt j.isLt]

theorem select_column (i j : Fin n) (h : A.1 j.val < n) :
    (block n n X * block n n (pins F n A.1)) i j = X i.val (A.1 j.val) := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (⟨A.1 j.val,h⟩ : Fin n) (mem_univ _)]
  · rw [pin_apply,ite_eq_left rfl,mul_one]; rfl
  · intro k _ ne
    have diff : k.val ≠ A.1 j.val := fun eq => ne (Fin.ext eq)
    rw [pin_apply,ite_eq_right diff,mul_zero]

theorem Reduced.restore (a : Reduced n n A) (s : Same n n X A.2) :
    block n n X * block n n (pins F n A.1) * block n n A.2 = block n n X := by
  ext i j
  rw [Matrix.mul_apply]
  change _ = X i.val j.val
  rw [s.expand a le_rfl j.isLt _ i.isLt]
  apply sum_congr rfl
  intro k _
  by_cases h : A.1 k.val < n
  · rw [select_column i k h,label,ite_eq_left h]
    rfl
  · have z := a.inactive k.val k.isLt
      ((a.limit _ k.isLt).antisymm (Nat.le_of_not_lt h)) _ j.isLt
    have eq : block n n A.2 k j = 0 := z
    rw [eq,z,mul_zero,mul_zero]

theorem Reduced.unit_col (a : Reduced n n A) (j k : Fin n)
    (e : A.1 k.val = j.val) (i : Fin n) :
    (block n n (pins F n A.1) * block n n A.2) i j =
      (1 : Matrix (Fin n) (Fin n) F) i j := by
  have eq (l : Fin n) :
      block n n A.2 l j = if l = k then 1 else 0 := by
    have h := a.pivot k.val k.isLt (by rw [e]; exact j.isLt) _ l.isLt
    simpa only [block,of_apply,e,Fin.ext_iff] using h
  simp only [Matrix.mul_apply,eq,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq',
    pin_apply,e,Matrix.one_apply]
  simp only [Fin.ext_iff]

theorem left_rows [DecidableEq F] (n : ℕ) (X : Grid F) :
    let A := rowOps n n X
    LeftRows (block n n X) (block n n (pins F n A.1) * transform n n A) := by
  let A := rowOps n n X
  obtain ⟨a,_,eq,s,_⟩ := rowOps_spec n n X
  change transform n n A * block n n X = block n n A.2 at eq
  constructor
  · rw [← Matrix.mul_assoc,Matrix.mul_assoc _ (transform _ _ _),eq]
    exact a.restore s
  · intro i j nz l
    rw [Matrix.mul_apply] at nz
    obtain ⟨k,_,t⟩ := exists_ne_zero_of_sum_ne_zero nz
    have u := (mul_ne_zero_iff.mp t).1
    rw [pin_apply] at u
    have e : A.1 k.val = i.val := by
      by_contra bad
      exact u (ite_eq_right (Ne.symm bad))
    rw [Matrix.mul_assoc,eq]
    exact a.unit_col i k e l

end NR53.Elim
