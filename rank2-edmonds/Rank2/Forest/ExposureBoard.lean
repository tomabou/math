import Rank2.Forest.ExposureContract

/-! Bordered cell matrices in the original coordinates. A frame is
extended by the identity on the extra scalar position. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {P : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


abbrev Port := Fin 2 ⊕ Unit
abbrev Face (K : Type) := Matrix Port Port K

def raw (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) : Face K :=
  Matrix.fromBlocks (block C i j) (col b i) (row a j) 0

def addOne (A : Mat2 K) : Face K :=
  Matrix.fromBlocks A 0 0 1

def pad (A : Mat2 K) : Face K :=
  Matrix.fromBlocks A 0 0 0

def shell (A : Mat2 K) : Face K :=
  Matrix.fromBlocks A src snk 0

def emb : Port ≃ Fin 3 :=
  (Equiv.sumCongr (Equiv.refl (Fin 2))
    (Equiv.ofUnique Unit (Fin 1))).trans finSumFinEquiv

def retract (A : Mat2 K) : Face K :=
  (undo A).submatrix emb emb

theorem shell_eq (A : Mat2 K) : shell A = (border A).submatrix emb emb := by
  ext p q
  rcases p with p|⟨⟩ <;> rcases q with q|⟨⟩
  · fin_cases p <;> fin_cases q <;> rfl
  · fin_cases p <;> rfl
  · fin_cases q <;> rfl
  · rfl

theorem shell_inverse {A : Mat2 K} (ha : A 1 0 ≠ 0) :
    shell A * retract A = 1 := by
  rw [shell_eq,retract,Matrix.submatrix_mul_equiv,border_undo ha]
  ext p q
  simp [Matrix.one_apply]

theorem shell_formula (A B D : Mat2 K) :
    shell A * retract B * shell D = shell (form A B D) := by
  rw [shell_eq,shell_eq,shell_eq,retract,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,border_product]

theorem addOne_inverse {A B : Mat2 K} (h : A*B = 1) : addOne A * addOne B = 1 := by
  simp only [addOne,Matrix.fromBlocks_multiply,h,Matrix.zero_mul,Matrix.mul_zero,
    Matrix.one_mul,add_zero,zero_add,Matrix.fromBlocks_one]

theorem pad_covariant (A B D : Mat2 K) :
    addOne A * pad B * addOne D = pad (A*B*D) := by
  simp only [addOne,pad,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,
    add_zero]

theorem pad_injective : Function.Injective (pad (K := K)) := by
  intro A B h
  exact (Matrix.fromBlocks_inj.mp h).1

theorem shell_difference (A B : Mat2 K) : shell A - shell B = pad (A-B) := by
  apply sub_eq_iff_eq_add.mpr
  simp only [pad,shell,Matrix.fromBlocks_add,zero_add,sub_add_cancel]

theorem unframe (hf : Framed a b P F G) (hi : P i = true) (hj : P j = true) :
    raw a C b i j = addOne (F i)*shell (cells F C G i j)*addOne (G j) := by
  have hb : F i*src = col b i := by
    ext t v
    cases v
    simp [src,Matrix.mul_apply,hf.input i hi]
  have ha : snk*G j = row a j := by
    ext v t
    cases v
    simp [snk,Matrix.mul_apply,Fin.sum_univ_two,hf.output j hj]
  simp only [raw,shell,addOne,Matrix.fromBlocks_multiply,Matrix.zero_mul,
    Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,zero_add,add_zero,hb,ha,
    cells,← Matrix.mul_assoc]
  rw [hf.inv i hi,Matrix.one_mul,Matrix.mul_assoc,hf.inv j hj,Matrix.mul_one]

end Rank2.Expose

