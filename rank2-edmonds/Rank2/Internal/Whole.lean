import Rank2.Internal.Chart
import Rank2.Internal.Cost

/-! Shifting an entire surface. Appending the scalar coordinate with
zero displacement lets dense evaluation use just one square product
shape. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Surface
open Pencil Transfer
open scoped Matrix

variable {m : ℕ} {K I J : Type} [Field K] {B S : Mid m K} {a : Left m K}
    {b : Right m K} {u : Fin m → K}

def join (m : ℕ) : Matrix (Ax m) (Line m) K :=
  (1 : Surface m K).submatrix id some

def extCoord (u : Fin m → K) : Ax m → K
  | none => 0
  | some i => u i.1

def diagonal (u : Fin m → K) : Surface m K := Matrix.diagonal (extCoord u)

def initial (a : Left m K) (B : Mid m K) (b : Right m K) := shape 0 a B b

theorem mul_join (M : Matrix I (Ax m) K) :
    M*join m = M.submatrix id some := by
  ext i j; simp [join,Matrix.mul_apply,Matrix.one_apply,mul_ite]

theorem join_mul (M : Matrix (Ax m) J K) :
    (join m)ᵀ*M = M.submatrix some id := by
  ext i j; simp [join,Matrix.mul_apply,Matrix.one_apply,ite_mul]

theorem core (M : Surface m K) : (join m)ᵀ*M*join m = M.mid := by
  rw [join_mul,mul_join]; rfl

theorem diagonal_eq (u : Fin m → K) :
    diagonal u = join m * scales u * (join m)ᵀ := by
  ext i j
  rw [Matrix.mul_apply]
  cases i <;> cases j <;>
    simp [scales,Matrix.mul_diagonal,Matrix.transpose_apply,join,Matrix.one_apply,
      Matrix.diagonal_apply,diagonal,extCoord,mul_ite,ite_mul]
  split <;> simp_all

theorem regular_iff (M : Surface m K) (u : Fin m → K) :
    regular M (diagonal u) ↔ regular M.mid (scales u) := by
  rw [diagonal_eq,restrict_regular,core]

theorem shape_regular (h : Resolves B (scales u) S) (a : Left m K) (b : Right m K) :
    regular (initial a B b) (diagonal u) :=
  (regular_iff _ _).mpr h.regular

theorem whole (h : Resolves B (scales u) S) (a : Left m K) (b : Right m K) :
    let M := initial a B b
    M + M * res M (diagonal u) * M = point a B S b := by
  dsimp only
  let M := initial a B b
  have hr : Resolves ((join m)ᵀ*M*join m) (scales u) S := by rw [core]; exact h
  rw [diagonal_eq,restrict_transfer _ hr,mul_join,join_mul]
  ext i j
  cases i <;> cases j
  · simp only [Matrix.add_apply,initial,shape,Matrix.of_apply,zero_add]; rfl
  · rfl
  · rfl
  · rfl

end Rank2.Internal.Surface
