import Rank2.Internal.Plain
import Rank2.Forest.ExposureContract
import Rank2.Internal.Fixed

/-! Cleared polynomial coordinates for the graph and the defect, valid
over any commutative ring. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Plain
open Pencil Transfer
open scoped Matrix
variable {m : ℕ} {R T : Type} [CommRing R] [CommRing T]
  {a : Left m R} {b : Right m R} {C : Mid m R}
  {i j : Fin m} {u v : Ix}

theorem signal_map (g : R →+* T) :
    g (signal a C b i j) = signal (a.map g) (C.map g) (b.map g) i j := by
  simp only [signal,Matrix.mul_apply,Fin.sum_univ_two,map_mul,map_add]
  rfl

theorem tag_map (g : R →+* T) :
    (tag a b i).map g = tag (a.map g) (b.map g) i := by
  rw [tag,tag,Matrix.map_mul]
  rfl

theorem trace_map (g : R →+* T) :
    (trace a C b i j).map g = trace (a.map g) (C.map g) (b.map g) i j := by
  have h : (signal a C b i j • (1 : Mat2 R)).map g =
      signal (a.map g) (C.map g) (b.map g) i j • (1 : Mat2 T) := by
    ext p q
    by_cases he : p = q <;> simp [he,signal_map]
  rw [trace,trace, Matrix.map_sub _ (map_sub g), Matrix.map_sub _ (map_sub g),
    Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul,h]
  rfl

theorem mark_map (g : R →+* T) :
    g (mark a C b i j u v) = mark (a.map g) (C.map g) (b.map g) i j u v := by
  rw [mark,mark,map_sub,map_mul,map_mul,←trace_map,←trace_map,←tag_map,←tag_map]
  rfl

theorem row_smul (x : R) : row (x • a) i = x • row a i := rfl
theorem col_smul (x : R) : col (x • b) i = x • col b i := rfl
theorem block_smul (x : R) : block (x • C) i j = x • block C i j := rfl

theorem signal_smul (x : R) :
    signal (x • a) (x • C) (x • b) i j = x^3 * signal a C b i j := by
  simp only [signal,signal,row_smul,block_smul,col_smul,Matrix.smul_mul,
    Matrix.mul_smul]
  simp only [Matrix.smul_apply,smul_eq_mul]; ring

theorem tag_smul (x : R) : tag (x • a) (x • b) i = x^2 • tag a b i := by
  rw [tag,tag,col_smul,row_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,sq]

theorem trace_smul (x : R) :
    trace (x • a) (x • C) (x • b) i j = x^3 • trace a C b i j := by
  simp only [trace, signal_smul, row_smul, col_smul, block_smul,
    Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_sub]
  ring_nf

theorem mark_smul (x : R) :
    mark (x • a) (x • C) (x • b) i j u v = x^5 * mark a C b i j u v := by
  rw [mark,mark,tag_smul,tag_smul,trace_smul,trace_smul]
  simp only [Matrix.smul_apply,smul_eq_mul]; ring

end Rank2.Internal.Plain
