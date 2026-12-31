import Rank2.Forest.Palette

/-! Two-component polynomial expressions. The same formulas are used
to test a determinant now and to preserve it at a merged point. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal

abbrev Duo (α : Type) := Fin 2 → Sum α

namespace Duo
variable {α K J T : Type} [Field K] {m w t : ℕ} {x : α → K}
    {a b : Duo α}

def col (x : α → K) (a : Duo α) : Vec K := Matrix.of fun i _ => (a i).value x
def row (x : α → K) (a : Duo α) : Cov K := Matrix.of fun _ i => (a i).value x

def Budget (a : Duo α) (w : ℕ) := ∀ i, (a i).weight ≤ w

def perp (a : Duo α) : Duo α := ![-a 1,a 0]

def dot (a b : Duo α) := a 0*b 0 + a 1*b 1

def cross (a b : Duo α) := dot (perp a) b

@[simp] theorem col_zero : col x 0 = 0 := rfl
@[simp] theorem row_zero : row x 0 = 0 := rfl

@[simp] theorem col_add : col x (a+b) = col x a + col x b := by
  ext i j; simp [col]

@[simp] theorem row_add : row x (a+b) = row x a + row x b := by
  ext i j; simp [row]

@[simp] theorem row_perp : row x (perp a) = Forest.perp (col x a) := by
  ext i j
  cases i
  fin_cases j <;> simp [perp,col,row]

@[simp] theorem dot_value : (dot a b).value x = (row x a * col x b) () () := by
  simp [dot,row,col,Matrix.mul_apply,Fin.sum_univ_two]

@[simp] theorem cross_value : (cross a b).value x = wedge (col x a) (col x b) := by
  rw [cross,dot_value,row_perp,wedge]

theorem Budget.perp (ha : Budget a w) : Budget (perp a) w := by
  intro i
  fin_cases i
  · simpa [Duo.perp] using ha 1
  · exact ha 0

theorem Budget.zero : Budget (0 : Duo α) 0 := fun _ => le_rfl

theorem Budget.mono (ha : Budget a w) (ht : w ≤ t) : Budget a t :=
  fun i => (ha i).trans ht

theorem Budget.add (ha : Budget a w) (hb : Budget b t) : Budget (a+b) (w+t) := by
  intro i
  rw [Pi.add_apply,Sum.weight_add]
  exact Nat.add_le_add (ha i) (hb i)

theorem Budget.dot (ha : Budget a w) (hb : Budget b t) :
    (dot a b).weight ≤ 2*w*t := by
  rw [Duo.dot,Sum.weight_add,show 2*w*t=w*t+w*t by ring]
  exact Nat.add_le_add ((Sum.weight_mul ..).trans (Nat.mul_le_mul (ha 0) (hb 0)))
    ((Sum.weight_mul ..).trans (Nat.mul_le_mul (ha 1) (hb 1)))

theorem Budget.cross (ha : Budget a w) (hb : Budget b t) :
    (cross a b).weight ≤ 2*w*t := ha.perp.dot hb

abbrev KeyVec (m : ℕ) (J T : Type) := Duo (Key m J T)

def terminal (i : Fin m) (c : J) : KeyVec m J T :=
  fun p => Sum.var (.terminal (i,p) c)

def block (i j : Fin m) (p : Fin 2) : KeyVec m J T :=
  fun q => Sum.var (.core (i,p) (j,q))

def apply (i j : Fin m) (a : KeyVec m J T) : KeyVec m J T :=
  fun p => dot (block i j p) a

def probe (P : Palette m J T K) (c : J) : Right m K := P.R.submatrix id (fun _ => c)

theorem terminal_budget (i : Fin m) (c : J) : Budget (terminal (T := T) i c) 3 :=
  fun _ => le_rfl

theorem block_budget (i j : Fin m) (p : Fin 2) :
    Budget (block (J := J) (T := T) i j p) 3 := fun _ => le_rfl

theorem Budget.act {a : KeyVec m J T} (h : Budget a w) (i j : Fin m) :
    Budget (apply i j a) (6*w) := fun p => (block_budget i j p).dot h

@[simp] theorem col_terminal (P : Palette m J T K) (i : Fin m) (c : J) :
    col P.read (terminal i c) = Internal.col (probe P c) i := by
  ext p u
  simp [col,terminal,probe,Palette.read]

@[simp] theorem col_apply (P : Palette m J T K) (i j : Fin m) (a : KeyVec m J T) :
    col P.read (apply i j a) = Internal.block P.C i j * col P.read a := by
  ext p u
  simp only [col,apply,dot,Sum.value_add,Sum.value_mul,block,Sum.value_var,Palette.read,
    Matrix.mul_apply,Matrix.of_apply,Internal.block_apply,Fin.sum_univ_two]

end Duo
end Rank2.Forest.Circuit
