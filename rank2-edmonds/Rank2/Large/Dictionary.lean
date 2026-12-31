import Rank2.Large.Pack

/-! Square basis dictionaries for several colour classes. Row j of the
stacked table belongs to one colour. A pivot changes the whole stack
by one outer product, supported on rows of that colour. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint

attribute [local simp] Matrix.vecMulVec_apply Matrix.row_apply

open Matrix Finset
variable {E I K : Type} [Field K] [DecidableEq I] {n : ℕ}

abbrev Slot (n : ℕ) (I : Type) := Fin n × I
abbrev Owner (n : ℕ) (I E : Type) := Slot n I → Option E

def basis (A : Matrix I E K) (o : Owner n I E) (c : Fin n) : Matrix I I K :=
  Matrix.of fun i j => match o (c,j) with
    | none => (1 : Matrix I I K) i j
    | some x => A i x

def block (X : Matrix (Slot n I) E K) (c : Fin n) := X.submatrix (Prod.mk c) id

def enter (o : Owner n I E) (j : Slot n I) (x : E) :=
  Function.update o j (some x)

def column (X : Matrix (Slot n I) E K) (j : Slot n I) (x : E) : Slot n I → K :=
  fun k => if k.1 = j.1 then ((if k = j then 1 else 0) - X k x) / X j x else 0

def pivot (X : Matrix (Slot n I) E K) (j : Slot n I) (x : E) :=
  X + vecMulVec (column X j x) (X.row j)

variable {A : Matrix I E K} {o : Owner n I E} {c : Fin n} {i : I}
  {X : Matrix (Slot n I) E K} {x : E} {j k : Slot n I}

theorem basis_enter (A : Matrix I E K) (o : Owner n I E) (c : Fin n) (i : I) (x : E) :
    basis A (enter o (c,i) x) c = (basis A o c).updateCol i (A.col x) := by
  ext u v
  by_cases h : v = i
  · subst v
    simp [basis,enter]
  · simp [basis,enter,Function.update_apply,h]

theorem basis_unchanged (h : c ≠ j.1) : basis A (enter o j x) c = basis A o c := by
  ext i u
  simp [basis,enter,Function.update_apply,show (c,u) ≠ j from fun e => h (congrArg Prod.fst e)]

theorem block_unchanged (h : c ≠ j.1) : block (pivot X j x) c = block X c := by
  ext i u
  simp [block,pivot,column,h]

variable [Fintype I]

def back (v : I → K) (i : I) :=
  1 + vecMulVec (fun k => ((if k = i then 1 else 0) - v k) / v i) (Pi.single i 1)

theorem block_pivot (X : Matrix (Slot n I) E K) (c : Fin n) (i : I) (x : E) :
    block (pivot X (c,i) x) c = back ((block X c).col x) i * block X c := by
  rw [back,Matrix.add_mul,Matrix.one_mul,vecMulVec_mul,single_one_vecMul]
  ext k u
  simp [block,pivot,column]

theorem back_right {v : I → K} (h : v i ≠ 0) :
    (1 : Matrix I I K).updateCol i v * back v i = 1 := by
  have he : (1 : Matrix I I K).updateCol i v =
      1 + vecMulVec (v - Pi.single i 1) (Pi.single i 1) := by
    ext u k
    by_cases b : k = i
    · subst k
      simp [Pi.single_apply, Matrix.one_apply]
    · simp [Pi.single_apply,b]
  rw [he, Matrix.add_mul, Matrix.one_mul, vecMulVec_mul]
  have hr : Pi.single i 1 ᵥ* back v i = fun k => ((Pi.single i 1 : I → K) k) / v i := by
    rw [single_one_vecMul]
    funext u
    by_cases hu : u = i
    · subst u
      simp [back]
      field_simp
      ring
    · simp [back,hu,Ne.symm hu]
  rw [hr]
  ext u k
  by_cases hk : k = i
  · subst k
    simp [back,Pi.single_apply]
    ring
  · simp [back,Pi.single_apply,hk]

structure Coordinates (A : Matrix I E K) (o : Owner n I E)
    (X : Matrix (Slot n I) E K) : Prop where
  unit : ∀ c, IsUnit (basis A o c)
  expand : ∀ c, basis A o c * block X c = A

def start (A : Matrix I E K) (n : ℕ) := A.submatrix (Prod.snd : Slot n I → I) id

theorem start_spec (A : Matrix I E K) (n : ℕ) :
    Coordinates A (fun _ => none) (start A n) := by
  have hb : ∀ c : Fin n, basis A (fun _ => none) c = 1 := fun _ => rfl
  constructor
  · intro c; rw [hb]; exact isUnit_one
  · intro c; rw [hb,Matrix.one_mul]; rfl

theorem Coordinates.pivot (h : Coordinates A o X) (hx : X j x ≠ 0) :
    Coordinates A (enter o j x) (pivot X j x) := by
  obtain ⟨c,i⟩ := j
  let V := (block X c).col x
  let U := (1 : Matrix I I K).updateCol i V
  have hi : U * back V i = 1 := back_right hx
  have he : basis A (enter o (c,i) x) c = basis A o c * U := by
    have hc : basis A o c *ᵥ V = A.col x :=
      col_mul_eq_mulVec_col.symm.trans (by rw [h.expand])
    unfold U
    rw [basis_enter,Matrix.mul_updateCol, Matrix.mul_one,hc]
  constructor
  · intro d
    by_cases e : d = c
    · subst d
      rw [he]
      exact (h.unit _).mul (isUnit_of_mul_isUnit_left (show IsUnit (U * back V i) by rw [hi]; exact isUnit_one))
    · rw [basis_unchanged e]
      exact h.unit d
  · intro d
    by_cases e : d = c
    · subst d
      rw [he,block_pivot,← Matrix.mul_assoc,Matrix.mul_assoc _ U,hi,Matrix.mul_one,h.expand]
    · rw [basis_unchanged e,block_unchanged e,h.expand]

theorem Coordinates.table (h : Coordinates A o X) (c : Fin n) :
    block X c = (basis A o c)⁻¹ * A := by
  have hh := nonsing_inv_mul_cancel_left _ (block X c)
    ((isUnit_iff_isUnit_det _).mp (h.unit c))
  rw [h.expand] at hh
  exact hh.symm

end Rank2.Large.Paint
