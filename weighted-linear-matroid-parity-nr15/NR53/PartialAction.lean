import NR53.Dense

/-! P.16.1. One pair of factors is a scalar-affine function of a specified column and row. This includes both kinds of diagonal mask as well as a fixed outer product. -/
set_option autoImplicit false
noncomputable section
namespace NR53.PartialMove
open Matrix Finset Elim
variable {F : Type} [Field F] {X : Type} {I : Type*} {n t i j b d : ℕ}

abbrev Side (F : Type) := ℕ × Mem F × Mem F
abbrev Op (F : Type) := Side F × Side F
abbrev Pair (F : Type) := Grid F × Grid F

def factor (s : Side F) (x : Mem F) (i : ℕ) : F := s.2.1 i + s.2.2 i * x i

def vec (a : Op F) (D : Grid F) := factor a.1 (fun i => D i a.1.1)
def cov (a : Op F) (D : Grid F) := factor a.2 (D a.2.1)

def change (a : Op F) (D : Grid F) : Grid F :=
  fun i j => D i j + vec a D i * cov a D j

def byRow (r : ℕ) (u q : Mem F) : Op F := ((0,u,fun _ => 0),(r,fun _ => 0,q))
def byCol (c : ℕ) (q v : Mem F) : Op F := ((c,fun _ => 0,q),(0,v,fun _ => 0))
def outer (u v : Mem F) : Op F := ((0,u,fun _ => 0),(0,v,fun _ => 0))

theorem row_eq (D : Grid F) (r : ℕ) (u q : Mem F) (i j : ℕ) :
    change (byRow r u q) D i j = D i j + u i * (D r j * q j) := by
  simp [change,vec,cov,byRow,factor,mul_comm]

theorem col_eq (D : Grid F) (c : ℕ) (q v : Mem F) (i j : ℕ) :
    change (byCol c q v) D i j = D i j + (q i * D i c) * v j := by
  simp [change,vec,cov,byCol,factor]

def execute (D : Grid F) (a : Mem (Op F)) : ℕ → Grid F
  | 0 => D
  | k+1 => change (a k) (execute D a k)

variable {a : Mem (Op F)} {D : Grid F} {W : Pair F}
structure Factors (D : Grid F) (a : Mem (Op F)) (b n t : ℕ) (W : Pair F) : Prop where
  col : ∀ k, k<n → ∀ i, i<t → W.1 k i = vec (a (b+k)) (execute D a (b+k)) i
  row : ∀ k, k<n → ∀ j, j<t → W.2 k j = cov (a (b+k)) (execute D a (b+k)) j

theorem Factors.sum (h : Factors D a b n t W) {l : ℕ} (le : l≤n) (hi : i<t) (hj : j<t) :
    execute D a (b+l) i j =
      execute D a b i j + ∑ k : Fin l, W.1 k.val i * W.2 k.val j := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc,← add_assoc _ _ (_ * _)]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [← ih (by omega),← add_assoc,execute,change,h.col k le i hi,h.row k le j hj]

def Known (a : Mem (Op F)) (b n t : ℕ) :=
  ∀ k, k<n → (a (b+k)).1.1 < t ∧ (a (b+k)).2.1 < t

structure At (D : Grid F) (a : Mem (Op F)) (b n t : ℕ) (Z : Pair F) : Prop where
  col : ∀ k, k<n → ∀ i, i<t → Z.1 k i = execute D a b i (a (b+k)).1.1
  row : ∀ k, k<n → ∀ j, j<t → Z.2 k j = execute D a b (a (b+k)).2.1 j

end NR53.PartialMove
