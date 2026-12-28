import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.Abel

/-!
# A graphic pivot and the two-probe formula

The old tree is indexed by A ⊕ I, its complement by B ⊕ J.
The exchange removes I and inserts J. The spaces I and J can have
different types, so the proof cannot silently identify an old edge
with a new edge or its mate. F is the exchange block and X its inverse.
The formula admits arbitrary boundary corrections, including ones
whose supports intersect the exchanged edge labels.
-/

namespace GMP.Graphic

open Matrix

abbrev Bit := ZMod 2
abbrev Vec (A : Type) := A → Bit
abbrev Mat (A B : Type) := Matrix A B Bit

variable {A B I J : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
    [DecidableEq A] [DecidableEq I] [DecidableEq J]

omit [Fintype A] [Fintype B] [DecidableEq A] in
private theorem twice (L : Mat A B) : L + L = 0 := by
  ext i j
  exact CharTwo.add_self_eq_zero _

/-- The new basis in the old coordinate system. -/
def basis (M : Mat A J) (F : Mat I J) : Mat (A ⊕ I) (A ⊕ J) :=
  fromBlocks 1 M 0 F

/-- The inverse change of basis. -/
def changeBasis (M : Mat A J) (X : Mat J I) : Mat (A ⊕ J) (A ⊕ I) :=
  fromBlocks 1 (M * X) 0 X

/-- All columns complementary to the new basis, expressed in the old basis. -/
def outside (L : Mat A B) (N : Mat I B) : Mat (A ⊕ I) (B ⊕ I) :=
  fromBlocks L 0 N 1

/-- The four blocks of the new fundamental matrix. -/
def pivot (L : Mat A B) (M : Mat A J) (N : Mat I B) (X : Mat J I) :
    Mat (A ⊕ J) (B ⊕ I) :=
  fromBlocks (L + M * X * N) (M * X) (X * N) X

omit [Fintype I] [DecidableEq J] in
theorem basis_right (M : Mat A J) (F : Mat I J) (X : Mat J I) (fx : F * X = 1) :
    basis M F * changeBasis M X = 1 := by
  simp only [basis, changeBasis, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, add_zero, zero_add, twice, fx, fromBlocks_one]

omit [DecidableEq I] in
theorem basis_left (M : Mat A J) (F : Mat I J) (X : Mat J I) (xf : X * F = 1) :
    changeBasis M X * basis M F = 1 := by
  simp only [basis, changeBasis, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc, add_zero, zero_add, twice, xf,
    fromBlocks_one]

omit [Fintype B] [DecidableEq J] in
theorem pivot_eq (L : Mat A B) (M : Mat A J) (N : Mat I B) (X : Mat J I) :
    pivot L M N X = changeBasis M X * outside L N := by
  simp only [pivot, changeBasis, outside, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, zero_add]

omit [Fintype B] [DecidableEq J] in
/-- The changed basis gives exactly the demanded old columns. -/
theorem pivot_represents (L : Mat A B) (M : Mat A J) (N : Mat I B)
    (F : Mat I J) (X : Mat J I) (fx : F * X = 1) :
    basis M F * pivot L M N X = outside L N := by
  rw [pivot_eq, ← Matrix.mul_assoc, basis_right M F X fx, Matrix.one_mul]

omit [Fintype B] in
/-- Any correct path oracle on the changed tree has these four blocks. -/
theorem pivot_unique (L : Mat A B) (M : Mat A J) (N : Mat I B)
    (F : Mat I J) (X : Mat J I) (xf : X * F = 1)
    (C' : Mat (A ⊕ J) (B ⊕ I)) (hc : basis M F * C' = outside L N) :
    C' = pivot L M N X := by
  rw [pivot_eq, ← hc, ← Matrix.mul_assoc, basis_left M F X xf, Matrix.one_mul]

omit [DecidableEq A] [DecidableEq I] [DecidableEq J] in
theorem block_eval (L : Mat A B) (M : Mat A J) (N : Mat I B) (F : Mat I J)
    (a : Vec A) (i : Vec I) (b : Vec B) (j : Vec J) :
    Sum.elim a i ⬝ᵥ fromBlocks L M N F *ᵥ Sum.elim b j =
      a ⬝ᵥ L *ᵥ b + a ⬝ᵥ M *ᵥ j + (i ⬝ᵥ N *ᵥ b + i ⬝ᵥ F *ᵥ j) := by
  rw [fromBlocks_mulVec, sumElim_dotProduct_sumElim, dotProduct_add, dotProduct_add]
  rfl

omit [DecidableEq A] in
/-- Equation (C1). The mixed dot products are essential when a physical
representative still uses an old label that has crossed to the other side. -/
theorem tree_residual (L : Mat A B) (M : Mat A J) (N : Mat I B)
    (F : Mat I J) (X : Mat J I) (fx : F * X = 1) (xf : X * F = 1)
    (a : Vec A) (i : Vec I) (b : Vec B) (j : Vec J)
    (h : Vec J) (g : Vec I) (raw : Bit) :
    raw + (a ᵥ* M + i ᵥ* F + h) ⬝ᵥ X *ᵥ (N *ᵥ b + F *ᵥ j + g) =
      Sum.elim a h ⬝ᵥ pivot L M N X *ᵥ Sum.elim b g +
        h ⬝ᵥ j + i ⬝ᵥ g + raw +
        Sum.elim a i ⬝ᵥ fromBlocks L M N F *ᵥ Sum.elim b j := by
  have l (u : Vec I) : i ᵥ* F ⬝ᵥ X *ᵥ u = i ⬝ᵥ u := by
    rw [← dotProduct_mulVec, mulVec_mulVec, fx, one_mulVec]
  have r : X *ᵥ F *ᵥ j = j := by rw [mulVec_mulVec, xf, one_mulVec]
  rw [add_dotProduct, add_dotProduct, l, ← dotProduct_mulVec, pivot, block_eval, block_eval]
  simp only [add_mulVec, ← mulVec_mulVec, mulVec_add, r, dotProduct_add]
  have hz := CharTwo.add_self_eq_zero (a ⬝ᵥ L *ᵥ b)
  rw [← add_zero (raw + _), ← hz]
  abel

/-- One implementation may change the basis through ordinary forest
exchanges. Its value is forced by the coordinate equation alone. -/
theorem tree_residual_of_basis (L : Mat A B) (M : Mat A J) (N : Mat I B)
    (F : Mat I J) (X : Mat J I) (fx : F * X = 1) (xf : X * F = 1)
    (C' : Mat (A ⊕ J) (B ⊕ I)) (hc : basis M F * C' = outside L N)
    (a : Vec A) (i : Vec I) (b : Vec B) (j : Vec J)
    (h : Vec J) (g : Vec I) (raw : Bit) :
    raw + (a ᵥ* M + i ᵥ* F + h) ⬝ᵥ X *ᵥ (N *ᵥ b + F *ᵥ j + g) =
      Sum.elim a h ⬝ᵥ C' *ᵥ Sum.elim b g +
        h ⬝ᵥ j + i ⬝ᵥ g + raw +
        Sum.elim a i ⬝ᵥ fromBlocks L M N F *ᵥ Sum.elim b j := by
  rw [pivot_unique L M N F X xf C' hc]
  exact tree_residual L M N F X fx xf a i b j h g raw

end GMP.Graphic
