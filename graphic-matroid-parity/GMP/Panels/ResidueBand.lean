import GMP.Panels.ResidueBlock
import GMP.Panels.Path

namespace GMP.Panels.Residue

open Matrix Finset Sum

variable {I J X : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix X X Bit} {u : I → X} {v w : J → X}


open UMP.Root UMP.Root.UnitStep

abbrev Half (k : ℕ) := Fin 2 × Fin (k+1)
abbrev Day (k : ℕ) := Half k ⊕ Half k

variable {k : ℕ} {L : X → ℕ} {p q : Half k → X}

structure Bands (A : Matrix X X Bit) (L : X → ℕ) (p q : Half k → X) : Prop where
  symmetric : ∀ x y, A x y = A y x
  grade : ∀ x y, A x y ≠ 0 → L x + L y = 2*k+1
  high : ∀ f, L (p f) = 2*k+1-f.2.val
  low : ∀ f, L (q f) = f.2.val

variable {i j : Half k}

theorem Bands.high_zero (b : Bands A L p q) (i j : Half k) : A (p i) (p j) = 0 := by
  by_contra e
  have g := b.grade _ _ e
  rw [b.high,b.high] at g
  omega

theorem Bands.low_zero (b : Bands A L p q) (i j : Half k) : A (q i) (q j) = 0 := by
  by_contra e
  have g := b.grade _ _ e
  rw [b.low,b.low] at g
  omega

theorem Bands.slot (b : Bands A L p q) (e : A (p i) (q j) ≠ 0) : i.2 = j.2 := by
  have g := b.grade _ _ e
  rw [b.high,b.low] at g
  exact Fin.ext (by omega)

def tile (A : Matrix X X Bit) (p q : Half k → X) (d : Fin (k+1)) : Matrix (Fin 2) (Fin 2) Bit :=
  .of fun i j => A (p (i,d)) (q (j,d))

theorem Bands.separate (b : Bands A L p q) : A.submatrix p q = blockDiagonal (tile A p q) := by
  ext i j
  rw [blockDiagonal_apply]
  by_cases e : i.2 = j.2
  · rw [ite_eq_left e]
    rcases i with ⟨i,a⟩
    rcases j with ⟨j,c⟩
    obtain rfl : a = c := e
    rfl
  exact (of_not_not (mt b.slot e)).trans (ite_eq_right e).symm

def sections (A : Matrix X X Bit) (p q : Half k → X) :=
  ∀ d, Cross (fun j => A (p (0,d)) (q (j,d))) (fun j => A (p (1,d)) (q (j,d))) 0 1

theorem Bands.regular (b : Bands A L p q) :
    (A.submatrix (Sum.elim p q) (Sum.elim p q)).det ≠ 0 ↔ sections A p q := by
  rw [skew_criterion b.symmetric b.high_zero b.low_zero,b.separate,det_blockDiagonal,
    prod_ne_zero_iff]
  simp only [mem_univ,true_implies,det_fin_two,tile,Matrix.of_apply,sub_ne_zero]
  rfl

end GMP.Panels.Residue

