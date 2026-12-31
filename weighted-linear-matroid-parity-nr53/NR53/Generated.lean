import NR53.Blank

/-! Explicit coefficient recovery. This includes dependent and zero rows.
An unused pivot slot has zero coefficient, so label 0 is harmless. -/
set_option autoImplicit false
namespace NR53.Elim
open Finset
variable {F : Type} [Field F] {X : Grid F} {A : Table F} {n w t : ℕ}

def label (w : ℕ) (A : Table F) (k : ℕ) := if A.1 k < w then A.1 k else 0

omit [Field F] in
theorem label_lt (hw : 0 < w) (A : Table F) (k : ℕ) : label w A k < w := by
  unfold label
  split <;> assumption

theorem Reduced.expand (a : Reduced n w A) {j : ℕ} (hj : j < w)
    (i : ℕ) (hi : i < n) :
    ∑ k : Fin n, A.2 i (label w A k.val) * A.2 k.val j = A.2 i j := by
  rw [sum_eq_single_of_mem (⟨i,hi⟩ : Fin n) (mem_univ _)]
  · by_cases h : A.1 i < w
    · simp [label,h,a.pivot i hi h i hi]
    · have e := a.inactive i hi ((a.limit i hi).antisymm (Nat.le_of_not_lt h)) j hj
      simp only [e,mul_zero]
  · intro k _ ne
    by_cases h : A.1 k.val < w
    · have hne : i ≠ k.val := fun e => ne (Fin.ext e.symm)
      simp [label,h,a.pivot _ k.isLt h i hi,hne]
    · have e := a.inactive k.val k.isLt
        ((a.limit k.val k.isLt).antisymm (Nat.le_of_not_lt h)) j hj
      rw [e,mul_zero]

theorem Same.expand (h : Same n t X A.2) (a : Reduced n w A) (hw : w ≤ t)
    {j : ℕ} (hj : j < w) (i : ℕ) (hi : i < n) :
    X i j = ∑ k : Fin n, X i (label w A k.val) * A.2 k.val j := by
  let u : Option (Fin n) → ℕ := fun k => Option.elim k j (fun k => label w A k.val)
  let c : Option (Fin n) → F := fun k => Option.elim k (-1) (fun k => A.2 k.val j)
  have hu : ∀ k, u k < t := by
    rintro (_ | k)
    · exact hj.trans_le hw
    · exact (label_lt (Nat.zero_lt_of_lt hj) _ _).trans_le hw
  have eq (Y : Grid F) (l : ℕ) :
      (∑ k, Y l (u k) * c k = 0) ↔ Y l j =
        ∑ k : Fin n, Y l (label w A k.val) * A.2 k.val j := by
    rw [Fintype.sum_option]
    simp [u,c,neg_add_eq_zero]
  have e : Relation n A.2 u c :=
    fun l hl => (eq _ _).mpr (a.expand hj l hl).symm
  exact (eq _ _).mp ((h u hu c).mpr e i hi)

end NR53.Elim
