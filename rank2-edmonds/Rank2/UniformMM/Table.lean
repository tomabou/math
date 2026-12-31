import Rank2.Formula

/-! Fixed finite data carried across all problem sizes. No coefficient
callback occurs in the input format of the generator. -/
set_option autoImplicit false
namespace Rank2.UniformMM
open MM

abbrev Tensor (r i k : ℕ) := Vector (Vector (Vector ℤ k) i) r

structure Rules (i j k r : ℕ) where
  a : Tensor r i k
  b : Tensor r k j
  c : Tensor r i j

variable {i j k r : ℕ}

def read (v : Tensor r i k) (l : Fin r) (x : Cell i k) : ℤ :=
  v[l.val][x.1.val][x.2.val]

def table (f : Fin r → Cell i k → ℤ) : Tensor r i k :=
  Vector.ofFn fun l => Vector.ofFn fun u => Vector.ofFn fun v => f l (u,v)

@[simp] theorem read_table (f : Fin r → Cell i k → ℤ) :
    read (table f) = f := by
  funext l x
  simp [read, table]

def freeze (F : Formula i j k r) : Rules i j k r :=
  ⟨table F.a,table F.b,table F.c⟩

structure Config where
  d : ℕ
  i : ℕ
  j : ℕ
  k : ℕ
  r : ℕ
  rules : Rules i j k r

end Rank2.UniformMM
