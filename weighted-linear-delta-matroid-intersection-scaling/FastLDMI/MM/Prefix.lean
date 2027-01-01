import FastLDMI.MM.Report

/-! An explicit rank factorization for each leading row submatrix. -/

namespace FastLDMI.MM.Schur
open Matrix Finset

variable {F : Type} [Field F] [DecidableEq F] {m n r : ℕ}
variable {A : Rect F m n} {G : Rect F n m}

def marks (b : Flags m) (hr : r ≤ m) : Finset (Fin r) :=
  univ.filter fun i => b (Fin.castLE hr i) = true

def rowIndex (b : Flags m) (hr : r ≤ m) (i : ↥(marks b hr)) : Fin m :=
  Fin.castLE hr i.1

theorem rowIndex_injective (b : Flags m) (hr : r ≤ m) :
    Function.Injective (rowIndex b hr) :=
  fun _ _ h => Subtype.ext (Fin.castLE_injective hr h)

theorem rowIndex_marked (b : Flags m) (hr : r ≤ m) (i : ↥(marks b hr)) :
    b (rowIndex b hr i) = true :=
  (mem_filter.mp i.2).2

theorem Profile.marked_identity (g : Profile A G) (hr : r ≤ m) :
    let f := rowIndex (diagonalBits (A*G)) hr
    A.submatrix f id * G.submatrix id f = 1 := by
  let f := rowIndex (diagonalBits (A*G)) hr
  ext i j
  change (A*G) (f i) (f j) = (1 : Matrix _ _ F) i j
  rw [g.rows.kept (rowIndex_marked _ _ i)]
  simp only [f, Matrix.one_apply, (rowIndex_injective _ _).eq_iff]

theorem Profile.leading_factor (g : Profile A G) (hr : r ≤ m) :
    let f := rowIndex (diagonalBits (A*G)) hr
    A.submatrix (Fin.castLE hr) id = (A*G).submatrix (Fin.castLE hr) f * A.submatrix f id := by
  let b := diagonalBits (A*G)
  let f := rowIndex b hr
  ext i j
  change A (Fin.castLE hr i) j = _
  have e : A (Fin.castLE hr i) j = (A*G*A) (Fin.castLE hr i) j := by rw [g.original]
  rw [e, Matrix.mul_apply, Matrix.mul_apply]
  symm
  refine Fintype.sum_of_injective f (rowIndex_injective _ _) _ _ ?_ (fun _ => rfl)
  intro k hk
  by_cases h : k.val < r
  · have no : diagonalBits (A*G) k = false := by
      cases eq : diagonalBits (A*G) k with
      | false => rfl
      | true =>
        have yes : (⟨k.val,h⟩ : Fin r) ∈ marks b hr :=
          mem_filter.mpr ⟨mem_univ _,eq⟩
        exact (hk ⟨⟨_,yes⟩,rfl⟩).elim
    rw [mul_zero_col A (g.rows.omitted no),zero_mul]
  · have lt : Fin.castLE hr i < k := Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_gt h)
    rw [g.rows.tri _ _ lt,zero_mul]

end FastLDMI.MM.Schur
