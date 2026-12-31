import Rank2.Internal.Cayley
import Rank2.Internal.Local

/-! Explicit constant-size local change of basis for active blocks.
The first basis vector is b and the second coordinate functional is a. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open scoped Classical
variable {K : Type} [Field K] {m : ℕ}
    {a : Left m K} {C : Mid m K} {b : Right m K} {s : Support m}
    {i j k l : Fin m}
abbrev Cells (m : ℕ) (K : Type) := Fin m → Fin m → Mat2 K
abbrev Frames (m : ℕ) (K : Type) := Fin m → Mat2 K

def axes (a : Left m K) (b : Right m K) : Frames m K := fun i =>
  Matrix.of fun p q =>
    if q = 0 then b (i,p) ()
    else if b (i,0) () = 0 then if p = 0 then (a () (i,0))⁻¹ else 0
    else if p = 0 then 0 else (a () (i,1))⁻¹

def coords (a : Left m K) (b : Right m K) : Frames m K := fun i =>
  Matrix.of fun p q =>
    if p = 0 then
      if b (i,0) () = 0 then if q = 0 then 0 else (b (i,1) ())⁻¹
      else if q = 0 then (b (i,0) ())⁻¹ else 0
    else a () (i,q)

def cells (F : Frames m K) (C : Mid m K) (G : Frames m K) : Cells m K :=
  fun i j => G i * block C i j * F j

structure Framed (a : Left m K) (b : Right m K) (s : Support m) (F G : Frames m K) : Prop where
  inv : ∀ i, s i = true → F i * G i = 1
  input : ∀ i, s i = true → ∀ p, F i p 0 = b (i,p) ()
  output : ∀ i, s i = true → ∀ p, G i 1 p = a () (i,p)

variable {F G : Frames m K}

theorem row_nonzero (h : row a i ≠ 0) : a () (i,0) ≠ 0 ∨ a () (i,1) ≠ 0 := by
  by_contra! hn
  apply h
  ext u p
  cases u
  fin_cases p <;> simp [hn]

theorem col_nonzero (h : col b i ≠ 0) : b (i,0) () ≠ 0 ∨ b (i,1) () ≠ 0 := by
  by_contra! hn
  apply h
  ext p u
  cases u
  fin_cases p <;> simp [hn]

theorem Single.axes_inv (h : Single a C b i) (ha : row a i ≠ 0) (hb : col b i ≠ 0) :
    coords a b i * axes a b i = 1 := by
  have e := h.first
  simp [direct, Matrix.mul_apply, Fin.sum_univ_two] at e
  by_cases h0 : b (i,0) () = 0
  · have h1 := (col_nonzero hb).resolve_left (not_not.mpr h0)
    have h2 : a () (i,1) = 0 := by
      simpa [h0,h1] using e
    have h3 := (row_nonzero ha).resolve_right (not_not.mpr h2)
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [coords,axes,Matrix.mul_apply,Fin.sum_univ_two,h0,h1,h2,h3]
  · have h1 : a () (i,1) ≠ 0 := by
      intro he
      have hh := (row_nonzero ha).resolve_right (not_not.mpr he)
      simp [h0,he,hh] at e
    ext p q
    fin_cases p <;> fin_cases q <;>
      simp [coords,axes,Matrix.mul_apply,Fin.sum_univ_two,h0,h1,e]

theorem Local.framed (h : Local a C b s) (ha : Active a b s) :
    Framed a b s (axes a b) (coords a b) := by
  refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  exact fun i hi => mul_eq_one_comm.mp ((h.single _ hi).axes_inv (ha i hi).1 (ha i hi).2)

theorem Framed.input_mul (h : Framed a b s F G) (hi : s i = true) :
    col b i = (F i).submatrix id (fun _ => 0) := by
  ext p u
  cases u
  exact (h.input _ hi _).symm

theorem Framed.output_mul (h : Framed a b s F G) (hi : s i = true) :
    row a i = (G i).submatrix (fun _ => 1) id := by
  ext u p
  cases u
  exact (h.output _ hi _).symm

private theorem sandwich (A Z B : Mat2 K) :
    (A.submatrix (fun _ : Unit => 1) id * Z * B.submatrix id (fun _ : Unit => 0)) () () =
      (A * Z * B) 1 0 := by
  simp [Matrix.mul_apply]

theorem Framed.hit (h : Framed a b s F G) (C : Mid m K) (hi : s i = true) (hj : s j = true) :
    Internal.hit a C b i j = cells F C G i j 1 0 := by
  rw [Internal.hit,h.output_mul hi,h.input_mul hj,sandwich]
  rfl

theorem Framed.reduce (h : Framed a b s F G) (hi : s i = true) {J : Type}
    (B : Matrix (Fin 2) J K) : F i * (G i * B) = B := by
  rw [← Matrix.mul_assoc, h.inv _ hi, Matrix.one_mul]

theorem Framed.triple (h : Framed a b s F G) (C : Mid m K) (hi : s i = true)
    (hj : s j = true) (hk : s k = true) :
    Internal.triple a C b i j k = (cells F C G i j * cells F C G j k) 1 0 := by
  rw [Internal.triple,h.output_mul hi,h.input_mul hk,
    Matrix.mul_assoc _ (block C i j) (block C j k),sandwich]
  simp only [cells,Matrix.mul_assoc,h.reduce hj]

theorem Framed.quadruple (h : Framed a b s F G) (C : Mid m K) (hi : s i = true)
    (hj : s j = true) (hk : s k = true) (hl : s l = true) :
    Internal.quadruple a C b i j k l =
    (cells F C G i j * cells F C G j k * cells F C G k l) 1 0 := by
  rw [Internal.quadruple,h.output_mul hi,h.input_mul hl,
    Matrix.mul_assoc _ (block C i j) (block C j k),
    Matrix.mul_assoc _ (block C i j * block C j k) (block C k l),sandwich]
  simp only [cells,Matrix.mul_assoc,h.reduce hj,h.reduce hk]

end Rank2.Internal
