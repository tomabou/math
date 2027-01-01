import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Field.Basic

/-!
Generalized inverse by recursive Schur complements.

After each step, `A * G` is lower triangular and `G * A` is upper
triangular. A selected row is immediately recovered by its row of `A * G`.
The other columns of `G` are zero. The same invariant holds after transposing.
These properties record the greedy row and column bases simultaneously.
-/

namespace FastLDMI.MM.Schur

open Matrix Finset

abbrev Rect (F : Type) (m n : ℕ) := Matrix (Fin m) (Fin n) F
abbrev Sq (F : Type) (n : ℕ) := Rect F n n

variable {F : Type} [Field F] {m n k : ℕ}

def lower (A : Sq F n) : Prop := ∀ i j, i < j → A i j = 0

def residual (A : Rect F m n) (G : Rect F n m) := A - A * G * A

def update (A : Rect F m n) (G H : Rect F n m) :=
  G + (1 - G * A) * H * (1 - A * G)

structure Front (A : Rect F m n) (G : Rect F n m) : Prop where
  tri : lower (A * G)
  choose : ∀ i, (∀ j, G j i = 0) ∨ (∀ k, (A * G) i k = (1 : Sq F m) i k)

structure Partial (A : Rect F m n) (G : Rect F n m) : Prop where
  rows : Front A G
  cols : Front Aᵀ Gᵀ

structure Profile (A : Rect F m n) (G : Rect F n m) : Prop extends Partial A G where
  done : residual A G = 0

variable {A : Rect F m n} {G H : Rect F n m}

theorem lower.add {X Y : Sq F n} (x : lower X) (y : lower Y) : lower (X+Y) := by
  intro i j h
  simp [x i j h,y i j h]

theorem lower.compl {X : Sq F n} (x : lower X) : lower (1-X) := by
  intro i j h
  simp [x i j h, h.ne]

theorem lower.mul {X Y : Sq F n} (x : lower X) (y : lower Y) : lower (X * Y) := by
  intro i j h
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro l _
  by_cases hl : i < l
  · rw [x _ _ hl, zero_mul]
  · rw [y _ _ (lt_of_le_of_lt (le_of_not_gt hl) h), mul_zero]

theorem residual_transpose (A : Rect F m n) (G : Rect F n m) :
    (residual A G)ᵀ = residual Aᵀ Gᵀ := by
  rw [residual, transpose_sub, transpose_mul, transpose_mul, ← Matrix.mul_assoc, residual]

theorem update_transpose (A : Rect F m n) (G H : Rect F n m) :
    (update A G H)ᵀ = update Aᵀ Gᵀ Hᵀ := by
  simp only [update, transpose_add, transpose_mul, transpose_sub, transpose_one, Matrix.mul_assoc]

theorem update_left (A : Rect F m n) (G H : Rect F n m) :
    A * update A G H = A * G + residual A G * H * (1 - A * G) := by
  rw [update, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_sub A,
    Matrix.mul_one, ← Matrix.mul_assoc, residual]

/-- Elimination at the next pivot changes the current residual by an
ordinary Schur correction. -/
theorem residual_update (A : Rect F m n) (G H : Rect F n m) :
    residual A (update A G H) = residual A G - residual A G * H * residual A G := by
  rw [residual, update_left, Matrix.add_mul, Matrix.mul_assoc (residual A G * H),
    Matrix.sub_mul, Matrix.one_mul, ← sub_sub, residual]

theorem mul_zero_col {B : Rect F n k} {j : Fin k} (A : Rect F m n) (h : ∀ i, B i j = 0)
    (i : Fin m) : (A * B) i j = 0 := by
  simp [Matrix.mul_apply,h]

theorem zero_row_mul {i : Fin m} (h : ∀ j, A i j = 0) (B : Rect F n k)
    (j : Fin k) : (A * B) i j = 0 := by
  simp [Matrix.mul_apply,h]

theorem unit_row_mul {P : Sq F m} {i : Fin m} (h : ∀ j, P i j = (1 : Sq F m) i j)
    (B : Rect F m n) (j : Fin n) : (P * B) i j = B i j := by
  simp [Matrix.mul_apply,h,Matrix.one_apply]

theorem Front.start (A : Rect F m n) : Front A 0 where
  tri := by intro i j _; simp
  choose i := .inl (fun _ => rfl)

theorem Front.step (p : Front A G) (q : Front (residual A G) H) :
    Front A (update A G H) := by
  constructor
  · rw [update_left]
    exact p.tri.add (q.tri.mul p.tri.compl)
  intro i
  rcases p.choose i with hz|hu
  · rcases q.choose i with hz'|hu'
    · left
      intro j
      have col := mul_zero_col A hz
      have col' := mul_zero_col (1 - G*A) hz'
      rw [update, Matrix.add_apply, hz, zero_add, Matrix.mul_apply]
      simp only [Matrix.sub_apply, col, sub_zero, Matrix.one_apply]
      simp [col']
    · right
      intro j
      rw [update_left, Matrix.add_apply, unit_row_mul hu', Matrix.sub_apply, add_sub_cancel]
  · right
    have hr : ∀ j, residual A G i j = 0 := by
      intro j
      rw [residual, Matrix.sub_apply, unit_row_mul hu, sub_self]
    intro j
    rw [update_left, Matrix.add_apply, zero_row_mul (zero_row_mul hr H), add_zero, hu]

theorem Partial.start (A : Rect F m n) : Partial A 0 where
  rows := Front.start _
  cols := by rw [transpose_zero]; exact Front.start _

theorem Partial.step (p : Partial A G) (q : Partial (residual A G) H) :
    Partial A (update A G H) where
  rows := p.rows.step q.rows
  cols := by
    rw [update_transpose]
    apply p.cols.step
    rw [← residual_transpose]
    exact q.cols

theorem Profile.transpose (p : Profile A G) : Profile Aᵀ Gᵀ where
  rows := p.cols
  cols := by simp only [transpose_transpose]; exact p.rows
  done := by rw [← residual_transpose, p.done, transpose_zero]

theorem Profile.original (p : Profile A G) : A * G * A = A :=
  (sub_eq_zero.mp p.done).symm

theorem Profile.reflexive (p : Profile A G) : G * A * G = G := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, sum_eq_single j]
  · rcases p.rows.choose j with hz|hu
    · simp [hz]
    · simp [hu]
  · intro l _ hl
    rcases p.rows.choose l with hz|hu
    · rw [hz,zero_mul]
    · rw [hu,Matrix.one_apply_ne hl,mul_zero]
  · simp

end FastLDMI.MM.Schur
