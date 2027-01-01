import PfaffianRecognition.Marks

/-!
# Explicit rank-two factors and small determinant updates
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian
open BoundedRank BoundedRank.Algorithm

variable {n m : ℕ} {F : Type} [Field F] {G : Graph n m} {ι : Type}

/-- A list of standard columns. -/
def cols (p : ι → Fin n) : Matrix (Fin n) ι F :=
  Matrix.of fun i j => if p j = i then 1 else 0

/-- A list of scaled standard rows. -/
def rows (p : ι → Fin n) (w : ι → F) : Matrix ι (Fin n) F :=
  Matrix.of fun i j => if p i = j then w i else 0

lemma cols_mul_rows [Fintype ι] (p q : ι → Fin n) (w : ι → F) (i j : Fin n) :
    (cols (F := F) p * rows q w) i j = ∑ r, if p r = i ∧ q r = j then w r else 0 := by
  simp only [Matrix.mul_apply,cols,rows,Matrix.of_apply,ite_mul,zero_mul,one_mul,ite_and]

lemma mul_cols (A : Mat n n F) (p : ι → Fin n) (i : Fin n) (j : ι) :
    (A * cols (F := F) p) i j = A i (p j) := by
  simp [Matrix.mul_apply,cols,mul_ite]

lemma rows_mul_cols (A : Mat n n F) (p q : ι → Fin n) (w : ι → F) (i j : ι) :
    (rows q w * (A * cols (F := F) p)) i j = w i * A (q i) (p j) := by
  rw [Matrix.mul_apply]
  simp only [mul_cols,rows,Matrix.of_apply,ite_mul,
    zero_mul, Fintype.sum_ite_eq]

lemma edge_ij (h : Simple G) (e : Fin m) (u : F) (i j : Fin n) :
    (if (G e).1 = i ∧ (G e).2 = j then u else 0) +
    (if (G e).2 = i ∧ (G e).1 = j then u else 0) =
    (u • edge G e) i j := by
  simp only [Matrix.smul_apply,smul_eq_mul,edge,Matrix.of_apply,Joins,
    Prod.ext_iff,mul_ite,mul_one,mul_zero]
  by_cases a : (G e).1 = i ∧ (G e).2 = j
  · have b : (G e).2 ≠ i := fun t => h.endpoints e (a.1.trans t.symm)
    rw [if_pos a,if_neg (fun t => b t.1),if_pos (Or.inl a),add_zero]
  · simp [a,and_comm]

def head (G : Graph n m) (e : Fin m) (b : Fin 2) : Fin n :=
  if b = 0 then (G e).1 else (G e).2

def tail (G : Graph n m) (e : Fin m) (b : Fin 2) : Fin n :=
  if b = 0 then (G e).2 else (G e).1

lemma factor_edge (h : Simple G) (e : Fin m) :
    (cols (F := F) (head G e) * rows (tail G e) (fun _ => (1 : F)) : Mat n n F) = edge G e := by
  ext i j
  rw [cols_mul_rows,Fin.sum_univ_two]
  exact (edge_ij h e (1 : F) i j).trans (by rw [one_smul])

theorem valid (h : Simple G) : Valid 2 (input G : Input n n m F) := by
  intro e
  change (edge G e : Mat n n F).rank ≤ 2
  rw [← factor_edge h]
  exact (Matrix.rank_mul_le_left _ _).trans
    ((Matrix.rank_le_card_width _).trans (by simp))

def blocks (G : Graph n m) : Blocks 2 n n m F :=
  (cols (fun r => head G r.1 r.2), rows (fun r => tail G r.1 r.2) (fun _ => 1))

theorem blocks_mul (h : Simple G) (x : Point m F) :
    (blocks G).1 * drive 2 x * (blocks G).2 = tutte G x := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_prod_type,tutte_sum,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  simp only [drive,Matrix.mul_diagonal,blocks,cols,rows,Matrix.of_apply,ite_mul,
    zero_mul,one_mul,mul_ite,mul_one,mul_zero,Fin.sum_univ_two,← ite_and]
  refine Eq.trans ?_ (edge_ij h e (x e) i j)
  exact congrArg₂ (· + ·) (if_congr and_comm rfl rfl) (if_congr and_comm rfl rfl)

theorem det_update {A : Mat n n F} (h : A.det ≠ 0) [Fintype ι] [DecidableEq ι]
    (U : Matrix (Fin n) ι F) (V : Matrix ι (Fin n) F) :
    (A+U*V).det = A.det * (1 + V * (A⁻¹ * U)).det := by
  rw [Matrix.det_one_add_mul_comm,← Matrix.det_mul,Matrix.mul_add, Matrix.mul_one,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),
    Matrix.one_mul]

lemma tutte_isSymm (G : Graph n m) (x : Point m F) : (tutte G x).IsSymm :=
  Matrix.ext fun i j => tutte_symm G x j i

lemma inv_symm (G : Graph n m) (x : Point m F) (i j : Fin n) :
    (tutte G x)⁻¹ i j = (tutte G x)⁻¹ j i := (tutte_isSymm G x).inv.apply j i

variable [CharP F 2]

/-- A symmetric zero-diagonal form in characteristic two is alternating. -/
lemma alternating (h : Simple G) (x : Point m F) (v : Fin n → F) :
    ∑ i, ∑ j, v i * (tutte G x i j * v j) = 0 := by
  rw [← Fintype.sum_prod_type' (f := fun i j => v i * (tutte G x i j * v j))]
  refine Finset.sum_involution (fun r _ => r.swap) ?_ ?_ ?_ ?_
  · rintro ⟨i,j⟩ _
    change v i * (tutte G x i j * v j) + v j * (tutte G x j i * v i) = 0
    rw [tutte_symm G x j i, mul_left_comm (v j),mul_comm (v j),
      ← mul_assoc,← mul_assoc,mul_comm (tutte G x i j) (v i),CharTwo.add_self_eq_zero]
  · rintro ⟨i,j⟩ _ a eq
    have t : j = i := congrArg Prod.fst eq
    subst j
    simp [tutte_diag h] at a
  · intros; exact Finset.mem_univ _
  · exact fun r _ => Prod.swap_swap r

lemma inv_diag (h : Simple G) {x : Point m F} (r : (tutte G x).det ≠ 0) (i : Fin n) :
    (tutte G x)⁻¹ i i = 0 := by
  let B := (tutte G x)⁻¹
  calc
    _ = (B * (tutte G x * B)) i i := by
      rw [show tutte G x * B = 1 from Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr r),
        Matrix.mul_one]
    _ = ∑ j, ∑ k, B j i * (tutte G x j k * B k i) := by
      simp only [Matrix.mul_apply,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [show B i j = B j i from inv_symm G x i j]
    _ = 0 := alternating h x (fun j => B j i)

end Pfaffian
