import Mathlib.Data.Fintype.Card

/-!
## 走査長を表す式
ループの長さは入力の三つの寸法から求める。係数と定数項を 312 以下の
リテラルに限定する。長さに依存する計算を型の中に隠さないため、各ループは
この式を持ち、実行時に添字演算で評価する。
-/
namespace LDMI

def inputSize (n x y : ℕ) := n + x + y + 1

structure Dimensions where
  n : ℕ
  x : ℕ
  y : ℕ

def Dimensions.limit (s : Dimensions) := 312 * inputSize s.n s.x s.y

structure Coefficients where
  publicSize : Fin 313
  leftSize : Fin 313
  rightSize : Fin 313
  extra : Fin 313

def Coefficients.eval (a : Coefficients) (s : Dimensions) : ℕ :=
  a.publicSize.val * s.n + a.leftSize.val * s.x + a.rightSize.val * s.y + a.extra.val

structure Extent (s : Dimensions) (k : ℕ) where
  expr : Coefficients
  exactSize : expr.eval s = k

theorem Extent.le {s : Dimensions} {k : ℕ} (e : Extent s k) : k ≤ s.limit := by
  rw [← e.exactSize]
  have mul (i : Fin 313) (m : ℕ) : i.val * m ≤ 312 * m :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
  have h := Nat.add_le_add (Nat.add_le_add (mul e.expr.publicSize s.n)
    (mul e.expr.leftSize s.x)) (mul e.expr.rightSize s.y)
  simp only [Coefficients.eval,Dimensions.limit,inputSize,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add h (Nat.le_of_lt_succ e.expr.extra.isLt)

/-- Two loop limits for a complete global interval and the entire
regeneration after one augmentation. -/
structure Periods (s : Dimensions) (V : Type) [Fintype V] where
  globalRounds : Extent s (6 * Fintype.card V + 3)
  internalRounds : Extent s (5 * Fintype.card V + 3)

end LDMI
