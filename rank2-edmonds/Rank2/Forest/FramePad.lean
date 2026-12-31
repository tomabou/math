import Rank2.Forest.Enlarge

/-! Padding a complementary-column frame with any number of zero rows
and transporting it to a new row indexing. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Padding
open Matrix

variable {I J D N K : Type} [Field K] [DecidableEq I] [DecidableEq D] [DecidableEq N]
    {M : Matrix I J K} {F : Data I J K}

def lift (D : Type) (L : Labels I J) : Labels (I ⊕ D) J
  | .inr d => .inr (.inr d)
  | .inl i => Sum.map id Sum.inl (L i)

def pad (D : Type) (M : Matrix I J K) := fromRows M (0 : Matrix D J K)

def enlarge (D : Type) [DecidableEq D] (F : Data I J K) : Data (I ⊕ D) J K :=
  ⟨lift D F.labels,fromBlocks F.left 0 0 1,pad D F.rows⟩

theorem basis_pad (M : Matrix I J K) (L : Labels I J) :
    basis (pad D M) (lift D L) = fromBlocks (basis M L) 0 0 1 := by
  ext (i|i) (j|j)
  · simp only [basis,submatrix_apply,id_eq,lift,fromBlocks_apply₁₁]
    cases L j <;> simp [pad,Matrix.one_apply]
  · simp [basis,lift]
  · simp only [basis,submatrix_apply,id_eq,lift,fromBlocks_apply₂₁]
    cases L j <;> simp [pad]
  · simp [basis,lift,Matrix.one_apply]

theorem valid_pad [Fintype I] [Fintype D] (h : Valid M F) :
    Valid (pad D M) (enlarge D F) := by
  constructor
  · simp only [enlarge,basis_pad,fromBlocks_multiply,h.transform,Matrix.mul_zero,
      Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul,fromBlocks_one]
  · simp only [enlarge,pad,fromBlocks_mul_fromRows,Matrix.mul_zero,
      Matrix.zero_mul,h.coordinates,add_zero]

omit [DecidableEq I] in
theorem full_pad (h : Full F) : Full (enlarge D F) := by
  rintro (i|i) hi j
  · have he : (F.labels i).isLeft = false := by
      change (Sum.map id (Sum.inl : I → I ⊕ D) (F.labels i)).isLeft = false at hi
      cases e : F.labels i <;> simp [e] at hi ⊢
    exact h i he j
  · rfl

def remap (e : I ≃ N) (L : Labels I J) : Labels N J :=
  fun n => Sum.map id e (L (e.symm n))

def reindex (e : I ≃ N) (F : Data I J K) : Data N J K :=
  ⟨remap e F.labels,F.left.submatrix e.symm e.symm,F.rows.submatrix e.symm id⟩

theorem basis_reindex (e : I ≃ N) (M : Matrix I J K) (L : Labels I J) :
    basis (M.submatrix e.symm id) (remap e L) =
    (basis M L).submatrix e.symm e.symm := by
  ext i j
  simp only [basis,submatrix_apply,id_eq,remap]
  cases L (e.symm j)
  · rfl
  · simp [Matrix.one_apply,Equiv.symm_apply_eq]

theorem valid_reindex [Fintype I] [Fintype N] (e : I ≃ N) (h : Valid M F) :
    Valid (M.submatrix e.symm id) (reindex e F) := by
  constructor
  · simp only [reindex,basis_reindex,←submatrix_mul _ _ _ _ _ e.symm.bijective,
      h.transform,submatrix_one_equiv]
  · simp only [reindex,←submatrix_mul _ _ _ _ _ e.symm.bijective,h.coordinates]

omit [DecidableEq I] [DecidableEq N] in
theorem full_reindex (e : I ≃ N) (h : Full F) : Full (reindex e F) := by
  intro n hn j
  have he : (F.labels (e.symm n)).isLeft = false := by
    simp only [reindex,remap] at hn
    cases h' : F.labels (e.symm n) <;> simp [h'] at hn ⊢
  exact h _ he _

def liftTo (E : I ⊕ D ≃ N) (F : Data I J K) := reindex E (enlarge D F)
def extendTo (E : I ⊕ D ≃ N) (M : Matrix I J K) := (pad D M).submatrix E.symm id
def names (E : I ⊕ D ≃ N) (L : Labels I J) := remap E (lift D L)

theorem valid [Fintype I] [Fintype D] [Fintype N]
    (E : I ⊕ D ≃ N) (h : Valid M F) : Valid (extendTo E M) (liftTo E F) :=
  valid_reindex E (valid_pad h)

omit [DecidableEq I] [DecidableEq N] in
theorem full (E : I ⊕ D ≃ N) (h : Full F) : Full (liftTo E F) :=
  full_reindex E (full_pad h)

end Rank2.Forest.Frame.Padding
