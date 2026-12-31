import Rank2.Prime.Taylor

/-! Componentwise coefficient formulas for matrix sums, products and scalar actions. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil Matrix
open scoped PowerSeries

variable {K : Type} [Field K] {a b c d e f : K}
  {I J T : Type} {m : ℕ}

def TM (X : Matrix I J (Ext K)) (A B C : Matrix I J K) :=
  ∀ i j, Taylor (X i j) (A i j) (B i j) (C i j)

namespace TM

variable {A B C : Matrix I J K} {D E F : Matrix J T K}
    {X Y : Matrix I J (Ext K)} {Z : Matrix J T (Ext K)}

theorem const (A : Matrix I J K) : TM (A.map (inc K)) A 0 0 :=
  fun i j => Taylor.const _

theorem var (A : Matrix I J K) :
    TM (ind K • A.map (inc K)) 0 A 0 := by
  intro i j
  simpa using (Taylor.var K).mul (Taylor.const (A i j))

theorem add {D E F : Matrix I J K} (h : TM X A B C) (k : TM Y D E F) :
    TM (X+Y) (A+D) (B+E) (C+F) := fun i j => (h i j).add (k i j)

theorem mul [Fintype J] (h : TM X A B C) (k : TM Z D E F) :
    TM (X*Z) (A*D) (A*E+B*D) (A*F+B*E+C*D) := by
  intro i t
  have hz := Taylor.sum Finset.univ (fun j _ => (h i j).mul (k j t))
  simp only [Finset.sum_add_distrib] at hz
  simpa only [Matrix.mul_apply,Matrix.add_apply] using hz

theorem exists_series (P : Matrix I J K⟦X⟧) :
    ∃ A B C : Matrix I J K, TM (P.map (emb K)) A B C :=
  ⟨P.map (PowerSeries.coeff 0),P.map (PowerSeries.coeff 1),P.map (PowerSeries.coeff 2),
    fun i j => ⟨P i j,rfl,rfl,rfl,rfl⟩⟩

theorem unique {D E F : Matrix I J K} (h : TM X A B C) (k : TM X D E F) :
    A=D ∧ B=E ∧ C=F :=
  ⟨Matrix.ext fun i j => ((h i j).unique (k i j)).1,
    Matrix.ext fun i j => ((h i j).unique (k i j)).2.1,
    Matrix.ext fun i j => ((h i j).unique (k i j)).2.2⟩

theorem mul_right [Fintype J] (h : TM X A B C) (D : Matrix J T K) :
    TM (X*D.map (inc K)) (A*D) (B*D) (C*D) := by simpa using h.mul (const D)

theorem mul_left [Fintype J] (A : Matrix I J K) (h : TM Z D E F) :
    TM (A.map (inc K)*Z) (A*D) (A*E) (A*F) := by simpa using (const A).mul h

theorem submatrix {U V : Type} (h : TM X A B C) (r : U → I) (l : V → J) :
    TM (X.submatrix r l) (A.submatrix r l) (B.submatrix r l) (C.submatrix r l) :=
  fun i j => h (r i) (l j)

end TM

end Rank2.Prime
