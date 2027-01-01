import FastLDMI.Star.Base

/-!
# Matrices respecting an integer filtration

A nonzero entry may only send a column to a row of smaller or equal
weight. Keeping the equal entries commutes with composition. Determinant
and inverse properties below do not require distinct weights.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Polar
variable {I J L K : Type} [Field K] {a : I → ℤ} {b : J → ℤ} {c : L → ℤ}
  {A : Matrix I J K} {B : Matrix J L K} {D : Matrix I J K}

def Respects (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) :=
  ∀ ⦃i j⦄, A i j ≠ 0 → a i ≤ b j

def lead (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) : Matrix I J K :=
  Matrix.of fun i j => if a i = b j then A i j else 0

theorem lead_apply (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) (i j) :
    lead a b A i j = if a i = b j then A i j else 0 := rfl

theorem lead_eq {i j} (e : a i = b j) : lead a b A i j = A i j := if_pos e

theorem lead_weight {i j} (e : lead a b A i j ≠ 0) : a i = b j := by
  by_contra n
  exact e (if_neg n)

@[simp] theorem lead_lead (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) :
    lead a b (lead a b A) = lead a b A := by
  ext i j; simp only [lead_apply]; split <;> rfl

@[simp] theorem lead_one [DecidableEq I] (a : I → ℤ) :
    lead a a (1 : Matrix I I K) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [lead_apply,one_apply,h]

@[simp] theorem lead_zero (a : I → ℤ) (b : J → ℤ) :
    lead a b (0 : Matrix I J K) = 0 := by ext; simp [lead_apply]

theorem lead_add (a : I → ℤ) (b : J → ℤ) (A D : Matrix I J K) :
    lead a b (A+D) = lead a b A + lead a b D := by
  ext; simp only [lead_apply,Matrix.add_apply]; split <;> simp

theorem lead_neg (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) :
    lead a b (-A) = -lead a b A := by ext; simp [lead_apply]; split <;> simp

theorem lead_transpose (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) :
    lead (-b) (-a) Aᵀ = (lead a b A)ᵀ := by ext i j; simp [lead_apply,eq_comm]

theorem lead_rows {V : Type} (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) (r : V → I) :
    lead (a ∘ r) b (A.submatrix r id) = (lead a b A).submatrix r id := rfl

namespace Respects

theorem zero (a : I → ℤ) (b : J → ℤ) : Respects a b (0 : Matrix I J K) :=
  fun _ _ e => (e rfl).elim

theorem one [DecidableEq I] (a : I → ℤ) : Respects a a (1 : Matrix I I K) := by
  intro i j h
  by_cases g : i = j
  · rw [g]
  exact (h (by simp [g])).elim

theorem eq_part (a : I → ℤ) (b : J → ℤ) (A : Matrix I J K) : Respects a b (lead a b A) :=
  fun _ _ h => (lead_weight h).le

theorem rows (h : Respects a b A) {V : Type} (r : V → I) :
    Respects (a ∘ r) b (A.submatrix r id) := fun _ _ e => h e

theorem transpose (h : Respects a b A) : Respects (-b) (-a) Aᵀ :=
  fun _ _ e => neg_le_neg (h e)

theorem neg (h : Respects a b A) : Respects a b (-A) :=
  fun _ _ e => h (by simpa using e)

theorem add (h : Respects a b A) (g : Respects a b D) : Respects a b (A + D) := by
  intro i j t
  by_contra bad
  have m : A i j = 0 := by by_contra z; exact bad (h z)
  have n : D i j = 0 := by by_contra z; exact bad (g z)
  exact t (by rw [Matrix.add_apply,m,n,add_zero])

theorem mul [Fintype J] (h : Respects a b A) (g : Respects b c B) : Respects a c (A*B) := by
  intro i k e
  by_contra bad
  apply e
  refine sum_eq_zero fun j _ => ?_
  by_contra nz
  have u := mul_ne_zero_iff.mp nz
  exact bad ((h u.1).trans (g u.2))

theorem lead_mul [Fintype J] (h : Respects a b A) (g : Respects b c B) :
    lead a c (A*B) = lead a b A * lead b c B := by
  ext i k
  rw [lead_apply,Matrix.mul_apply,Matrix.mul_apply]
  by_cases p : a i = c k
  · rw [if_pos p]
    refine sum_congr rfl fun j _ => ?_
    by_cases u : a i = b j
    · rw [lead_eq u,lead_eq (u.symm.trans p)]
    rw [lead_apply,if_neg u,zero_mul]
    by_contra nz
    have d := mul_ne_zero_iff.mp nz
    exact u (le_antisymm (h d.1) ((g d.2).trans p.ge))
  · rw [if_neg p]
    symm; refine sum_eq_zero fun j _ => ?_
    by_contra nz
    have d := mul_ne_zero_iff.mp nz
    exact p ((lead_weight d.1).trans (lead_weight d.2))

end Respects
end FastLDMI.Polar
