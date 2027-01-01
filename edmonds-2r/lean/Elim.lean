import Height

/-! # Rectangular elimination by rank-one updates

At an intermediate stage, `G` is the inverse of a selected square minor
of `M`, extended by zeros. The selected rows of `left M G` and columns of
`right M G` vanish. The algorithm keeps both of these matrices and the
residual. A single step updates all four arrays by outer products.
-/

set_option autoImplicit false
noncomputable section
open Matrix
namespace SymbolicRank.Elim

section Update
variable {J K F : Type} [Field F]

/-- The sign is positive for the padded inverse and negative for the
two projections and the residual. -/
def bump (pos : Bool) (M : Matrix J K F) (p : F) (x : J → F) (y : K → F) :=
  if pos then M + p⁻¹ • vecMulVec x y else M - p⁻¹ • vecMulVec x y

def cell (pos : Bool) (a p x y : F) :=
  if pos then a + p⁻¹ * (x * y) else a - p⁻¹ * (x * y)

theorem bump_apply (pos : Bool) (M : Matrix J K F) (p : F) (x : J → F) (y : K → F)
    (i : J) (j : K) : bump pos M p x y i j = cell pos (M i j) p (x i) (y j) := by
  cases pos <;> rfl

end Update

variable {J K F : Type} [Field F] [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (M : Matrix J K F) (G : Matrix K J F)

/-- Zero on the selected rows. -/
def left : Matrix J J F := 1 - M * G

/-- Zero on the selected columns. -/
def right : Matrix K K F := 1 - G * M

/-- A zero residual means exactly that `M * G * M = M`. -/
def residual : Matrix J K F := M - M * G * M

/-- Inverse update for a pivot at row `i`, column `j`. -/
def update (i : J) (j : K) : Matrix K J F :=
  G + (residual M G i j)⁻¹ • vecMulVec ((right M G).col j) ((left M G).row i)

omit [DecidableEq K] in
theorem left_mul : left M G * M = residual M G := by
  rw [left,Matrix.sub_mul,Matrix.one_mul,residual]

omit [DecidableEq J] in
theorem mul_right : M * right M G = residual M G := by
  rw [right,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,residual]

omit [DecidableEq J] in
theorem mul_right_col (j : K) : M *ᵥ (right M G).col j = (residual M G).col j := by
  change (M * right M G).col j = _
  rw [mul_right]

omit [DecidableEq K] in
theorem left_row_mul (i : J) : (left M G).row i ᵥ* M = (residual M G).row i := by
  change (left M G * M).row i = _
  rw [left_mul]

theorem left_update (i : J) (j : K) :
    left M (update M G i j) = left M G -
      (residual M G i j)⁻¹ • vecMulVec ((residual M G).col j) ((left M G).row i) := by
  rw [left,update,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_vecMulVec,mul_right_col,
    sub_add_eq_sub_sub]
  rfl

theorem right_update (i : J) (j : K) :
    right M (update M G i j) = right M G -
      (residual M G i j)⁻¹ • vecMulVec ((right M G).col j) ((residual M G).row i) := by
  rw [right,update,Matrix.add_mul,Matrix.smul_mul,Matrix.vecMulVec_mul,left_row_mul,
    sub_add_eq_sub_sub]
  rfl

theorem residual_update (i : J) (j : K) :
    residual M (update M G i j) = residual M G -
      (residual M G i j)⁻¹ • vecMulVec ((residual M G).col j) ((residual M G).row i) := by
  rw [← left_mul,left_update,Matrix.sub_mul,left_mul,Matrix.smul_mul,Matrix.vecMulVec_mul,
    left_row_mul]

/-- Invariant on the selected minor and its padded inverse. -/
structure Valid {r : ℕ} (f : Fin r → J) (g : Fin r → K) : Prop where
  injRow : Function.Injective f
  injCol : Function.Injective g
  suppRow : ∀ i, i ∉ Set.range f → ∀ j, G j i = 0
  suppCol : ∀ j, j ∉ Set.range g → ∀ i, G j i = 0
  row : ∀ a i, left M G (f a) i = 0
  col : ∀ a j, right M G j (g a) = 0

theorem initial : Valid M 0 (Fin.elim0 : Fin 0 → J) (Fin.elim0 : Fin 0 → K) where
  injRow := fun x => Fin.elim0 x
  injCol := fun x => Fin.elim0 x
  suppRow := fun _ _ _ => rfl
  suppCol := fun _ _ _ => rfl
  row := fun a => Fin.elim0 a
  col := fun a => Fin.elim0 a

variable {M G} {r : ℕ} {f : Fin r → J} {g : Fin r → K} {i : J} {j : K}

namespace Valid

theorem rzero (h : Valid M G f g) (a : Fin r) (j : K) :
    residual M G (f a) j = 0 := by
  rw [← left_mul,Matrix.mul_apply]
  simp [h.row]

theorem czero (h : Valid M G f g) (a : Fin r) (i : J) :
    residual M G i (g a) = 0 := by
  rw [← mul_right,Matrix.mul_apply]
  simp [h.col]

theorem freshRow (h : Valid M G f g) (p : residual M G i j ≠ 0) : i ∉ Set.range f := by
  rintro ⟨a,rfl⟩
  exact p (h.rzero a j)

theorem freshCol (h : Valid M G f g) (p : residual M G i j ≠ 0) : j ∉ Set.range g := by
  rintro ⟨a,rfl⟩
  exact p (h.czero a i)

theorem cols (h : Valid M G f g) : r ≤ Fintype.card K := by
  simpa using Fintype.card_le_of_injective g h.injCol

theorem rows (h : Valid M G f g) : r ≤ Fintype.card J := by
  simpa using Fintype.card_le_of_injective f h.injRow

theorem step (h : Valid M G f g) (p : residual M G i j ≠ 0) :
    Valid M (update M G i j) (Fin.cons i f) (Fin.cons j g) := by
  refine ⟨Fin.cons_injective_of_injective (h.freshRow p) h.injRow,
    Fin.cons_injective_of_injective (h.freshCol p) h.injCol,?_,?_,?_,?_⟩
  · intro a ha b
    rw [Fin.range_cons,Set.mem_insert_iff,not_or] at ha
    have z : left M G i a = 0 := by
      simp [left,Ne.symm ha.1,Matrix.mul_apply,h.suppRow _ ha.2]
    simp [update,vecMulVec_apply,h.suppRow a ha.2,z]
  · intro b hb a
    rw [Fin.range_cons,Set.mem_insert_iff,not_or] at hb
    have z : right M G b j = 0 := by
      simp [right,hb.1,Matrix.mul_apply,h.suppCol _ hb.2]
    simp [update,vecMulVec_apply,h.suppCol b hb.2,z]
  · intro s a
    rw [left_update]
    cases s using Fin.cases with
    | zero => simp [vecMulVec_apply,inv_mul_cancel_left₀ p]
    | succ s => simp [vecMulVec_apply,h.row,h.rzero]
  · intro s b
    rw [right_update]
    cases s using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
        Matrix.vecMulVec_apply,Matrix.col_apply,Matrix.row_apply]
      rw [mul_comm (right M G b j),inv_mul_cancel_left₀ p,sub_self]
    | succ s => simp [vecMulVec_apply,h.col,h.czero]

/-- Restricting to the selected rows and columns displays the right inverse. -/
theorem minor_mul (h : Valid M G f g) :
    M.submatrix f g * G.submatrix g f = 1 := by
  ext a b
  calc
    _ = (M * G) (f a) (f b) := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      exact Fintype.sum_of_injective g h.injCol _ _
        (fun j hj => by simp [h.suppCol j hj]) (fun _ => rfl)
    _ = (1 : Matrix (Fin r) (Fin r) F) a b := by
      have u := h.row a (f b)
      rw [left,Matrix.sub_apply,sub_eq_zero] at u
      rw [← u]
      simp only [Matrix.one_apply,h.injRow.eq_iff]

theorem minor_inv (h : Valid M G f g) :
    G.submatrix g f = (M.submatrix f g)⁻¹ :=
  (Matrix.inv_eq_right_inv h.minor_mul).symm

theorem minor_ne (h : Valid M G f g) : (M.submatrix f g).det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse h.minor_mul).ne_zero

/-- At zero residual the selected minor is maximal. -/
theorem finished (h : Valid M G f g) (z : residual M G = 0) :
    M * G * M = M ∧ M.rank = r := by
  have piv : M * G * M = M := (sub_eq_zero.mp z).symm
  refine ⟨piv,le_antisymm ?_ (minorBound _ h.minor_ne)⟩
  have fact : M.submatrix id g * (G * M).submatrix g id = M := by
    calc
      _ = M * (G * M) := by
        ext i j
        rw [Matrix.mul_apply,Matrix.mul_apply]
        apply Fintype.sum_of_injective g h.injCol
        · intro k hk
          simp [Matrix.mul_apply,h.suppCol k hk]
        · intro
          rfl
      _ = M := by rw [← Matrix.mul_assoc,piv]
  calc
    _ = (M.submatrix id g * (G * M).submatrix g id).rank := congrArg Matrix.rank fact.symm
    _ ≤ (M.submatrix id g).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (Fin r) := Matrix.rank_le_card_width _
    _ = r := Fintype.card_fin _

end Valid

/-- On square matrices the rank suffices to decide invertibility. -/
theorem square {A B : Matrix J J F} (p : A * B * A = A) (h : A.rank = Fintype.card J) :
    IsUnit A ∧ B = A⁻¹ := by
  have u : IsUnit A.det := isUnit_iff_ne_zero.mpr ((rankDet A).mp h)
  have eq : A * B = 1 := by
    calc
      _ = A * B * A * A⁻¹ := (A.mul_nonsing_inv_cancel_right _ u).symm
      _ = 1 := by rw [p,A.mul_nonsing_inv u]
  exact ⟨A.isUnit_iff_isUnit_det.mpr u,(Matrix.inv_eq_right_inv eq).symm⟩

end SymbolicRank.Elim
