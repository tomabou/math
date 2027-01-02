import SEDC.Encoding
import SEDC.Graph

/-!
# Weights for the two matrix blocks

The diagonal of X represents fixed points. An allowed off-diagonal entry
costs one. Every other variable has the sentinel weight, so any monomial
containing it has weight above all possible cycle lengths.
-/

set_option autoImplicit false

namespace SEDC

variable {n : ℕ}

def blockWeight (G : Graph n) (e : Fin (n * n)) : ℤ :=
  let p : Fin n × Fin n := finProdFinEquiv.symm e
  if p.1 = p.2 then 0 else if G p.1 p.2 = true then 1 else (n : ℤ) + 1

def graphWeight (G : Graph n) (z : Fin (n*n + n*n)) : ℤ :=
  if h : z.val < n*n then blockWeight G ⟨z.val, h⟩ else (n : ℤ) + 1

@[simp] theorem w_x (G : Graph n) (i j : Fin n) :
    graphWeight G (xIdx i j) =
      if i = j then 0 else if G i j = true then 1 else (n : ℤ) + 1 := by
  have hx : (xIdx i j).val < n*n := (finProdFinEquiv (i, j)).isLt
  rw [graphWeight, dif_pos hx]
  change blockWeight G (finProdFinEquiv (i, j)) = _
  simp only [blockWeight, Equiv.symm_apply_apply]

@[simp] theorem w_y (G : Graph n) (i j : Fin n) :
    graphWeight G (yIdx i j) = (n : ℤ) + 1 := by
  have hy : n*n ≤ (yIdx i j).val := Nat.le_add_right _ _
  rw [graphWeight, dif_neg (not_lt.mpr hy)]

theorem graphWeight_bounds (G : Graph n) (z : Fin (n*n + n*n)) :
    0 ≤ graphWeight G z ∧ graphWeight G z ≤ (n : ℤ) + 1 := by
  rcases idx_cases z with ⟨i,j,rfl⟩ | ⟨i,j,rfl⟩
  · rw [w_x]
    split_ifs <;> omega
  · rw [w_y]
    omega

theorem graphWeight_nonneg (G : Graph n) (z : Fin (n*n + n*n)) :
    0 ≤ graphWeight G z := (graphWeight_bounds G z).1

theorem graphWeight_natAbs_le (G : Graph n) (z : Fin (n*n + n*n)) :
    (graphWeight G z).natAbs ≤ n + 1 := by
  have := graphWeight_bounds G z
  omega

end SEDC
