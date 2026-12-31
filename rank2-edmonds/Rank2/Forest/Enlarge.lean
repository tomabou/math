import Rank2.Forest.Repair

/-! Appending a row to the complement table, and deleting one column.
The extra row starts at zero with its own unit column. One rank-one
update then writes that row. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame
open Matrix

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I]
    {M : Matrix I J K} {F : Data I J K}

def units (M : Matrix I J K) : Data I J K :=
  ⟨Sum.inr,1,M⟩

theorem valid_units (M : Matrix I J K) : Valid M (units M) :=
  ⟨Matrix.one_mul _,Matrix.one_mul _⟩

omit [Fintype I] in
theorem full_zero : Full (units (0 : Matrix I J K)) := fun _ _ _ => rfl

def lift (L : Labels I J) : Labels (I ⊕ Unit) J
  | .inr _ => .inr (.inr ())
  | .inl i => Sum.map id Sum.inl (L i)

def pad (M : Matrix I J K) : Matrix (I ⊕ Unit) J K :=
  fromRows M (0 : Matrix Unit J K)

def enlarge (F : Data I J K) : Data (I ⊕ Unit) J K :=
  ⟨lift F.labels,fromBlocks F.left 0 0 1,pad F.rows⟩

omit [Fintype I] in
theorem basis_pad (M : Matrix I J K) (L : Labels I J) :
    basis (pad M) (lift L) = fromBlocks (basis M L) 0 0 1 := by
  ext (i|i) (j|j)
  · simp only [basis,submatrix_apply,id_eq,lift,fromBlocks_apply₁₁]
    cases L j <;> simp [pad,Matrix.one_apply]
  · simp [basis,lift]
  · simp only [basis,submatrix_apply,id_eq,lift,fromBlocks_apply₂₁]
    cases L j <;> simp [pad]
  · simp [basis,lift]

theorem Valid.enlarge (h : Valid M F) : Valid (pad M) (Frame.enlarge F) := by
  constructor
  · simp only [Frame.enlarge,basis_pad,fromBlocks_multiply,h.transform,Matrix.mul_zero,
      Matrix.zero_mul,zero_add,add_zero,Matrix.one_mul,fromBlocks_one]
  · simp only [Frame.enlarge,pad,fromBlocks_mul_fromRows,Matrix.mul_zero,
      Matrix.zero_mul,h.coordinates,add_zero]

omit [Fintype I] [DecidableEq I] in
theorem Full.enlarge (h : Full F) : Full (Frame.enlarge F) := by
  rintro (i|i) hi j
  · have he : (F.labels i).isLeft = false := by
      change (Sum.map id (Sum.inl : I → I ⊕ Unit) (F.labels i)).isLeft = false at hi
      cases e : F.labels i <;> simp [e] at hi ⊢
    exact h i he j
  · rfl

omit [Fintype I] in
theorem write_row (M : Matrix I J K) (u : Matrix Unit J K) :
    fromRows M u = pad M + basisCol (.inr ()) * u := by
  ext (i|i) j <;> simp [pad,basisCol,special,mul_unit]

theorem add_row [Fintype J] (h : Valid M F) (hf : Full F) (u : Matrix Unit J K) :
    ∃ G H, First (pad M) (enlarge F) (basisCol (.inr ())) u G ∧
      Repairs (fromRows M u) 2 G H ∧ Valid (fromRows M u) H ∧ Full H ∧
      Changes (lift F.labels) H.labels 3 := by
  simp only [write_row M u]
  exact update h.enlarge hf.enlarge _ _
omit [Fintype I] [DecidableEq I] in
theorem erase [DecidableEq J] (M : Matrix I J K) (j : J) :
    M.updateCol j 0 = M + (-(atCol M j)) * special j := by
  ext i k
  by_cases he : k = j
  · subst k
    simp [atCol,mul_unit,special]
  · simp [mul_unit,special,he]

theorem erase_column [Fintype J] [DecidableEq J] (h : Valid M F) (hf : Full F) (j : J) :
    ∃ G H, First M F (-(atCol M j)) (special j) G ∧
      Repairs (M.updateCol j 0) 2 G H ∧ Valid (M.updateCol j 0) H ∧ Full H ∧
      Changes F.labels H.labels 3 := by
  simp only [erase]
  exact update h hf _ _

end Rank2.Forest.Frame
