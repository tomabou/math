import Rank2.Meso.Initialize

/-! Append matching factor columns and rows. The contracted product is exactly the sum of the two earlier products. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
    {A : Held m n p a K} {F : Change m n p s K}

variable {I J : Type} [Fintype I] [Fintype J] {V : Wire} {z : V K}

def cols (A : Matrix I (Line a) K) (B : Matrix I (Line s) K) : Matrix I (Line (a+s)) K :=
  Matrix.of fun i j => Fin.append (fun k => A i (k,j.2)) (fun k => B i (k,j.2)) j.1

def rows (A : Matrix (Line a) J K) (B : Matrix (Line s) J K) : Matrix (Line (a+s)) J K :=
  Matrix.of fun i j => Fin.append (fun k => A (k,i.2) j) (fun k => B (k,i.2) j) i.1

omit [DecidableEq K] [Fintype I] [Fintype J] in
theorem cols_rows (A : Matrix I (Line a) K) (B : Matrix I (Line s) K)
    (D : Matrix (Line a) J K) (E : Matrix (Line s) J K) :
    cols A B * rows D E = A*D + B*E := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Fin.sum_univ_add]
  simp [cols,rows]

def stackCols (x : Code V (Mat I (Line a))) (y : Code V (Mat I (Line s))) :
    Code V (Mat I (Line (a+s))) :=
  matrix fun i j =>
    Fin.append (fun k => Code.get x i (k,j.2)) (fun k => Code.get y i (k,j.2)) j.1

def stackRows (x : Code V (Mat (Line a) J)) (y : Code V (Mat (Line s) J)) :
    Code V (Mat (Line (a+s)) J) :=
  matrix fun i j =>
    Fin.append (fun k => Code.get x (k,i.2) j) (fun k => Code.get y (k,i.2) j) i.1

theorem stackCols_ok {A : Matrix I (Line a) K} {B : Matrix I (Line s) K}
    {x : Code V (Mat I (Line a))} {y : Code V (Mat I (Line s))}
    (hx : Cost g x z A 0 h) (hy : Cost g y z B 0 h) :
    Cost g (stackCols x y) z (cols A B)
      (matCost (Fintype.card I) (Fintype.card (Line (a+s))) 4) h := by
  apply Cost.matrix
  rintro i ⟨j,l⟩
  refine Fin.addCases (m := a) (n := s) ?_ ?_ j
  · intro u
    simp only [cols,Matrix.of_apply,Fin.append_left]
    exact hx.cell i (u,l)
  · intro u
    simp only [cols,Matrix.of_apply,Fin.append_right]
    exact hy.cell i (u,l)

theorem stackRows_ok {A : Matrix (Line a) J K} {B : Matrix (Line s) J K}
    {x : Code V (Mat (Line a) J)} {y : Code V (Mat (Line s) J)}
    (hx : Cost g x z A 0 h) (hy : Cost g y z B 0 h) :
    Cost g (stackRows x y) z (rows A B)
      (matCost (Fintype.card (Line (a+s))) (Fintype.card J) 4) h := by
  apply Cost.matrix
  rintro ⟨i,l⟩ j
  refine Fin.addCases (m := a) (n := s) ?_ ?_ i
  · intro u
    simp only [rows,Matrix.of_apply,Fin.append_left]
    exact hx.cell (u,l) j
  · intro u
    simp only [rows,Matrix.of_apply,Fin.append_right]
    exact hy.cell (u,l) j

end Delay
end Rank2.Meso
