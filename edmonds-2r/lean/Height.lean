import RankTwo

/-! # Field arithmetic and scalar heights

Each gate performs one field operation. A height function measures the
size of a stored scalar. We will use the binary height of a rational
number or the degree of a rational function. The zero height suffices
when counting operations over the input field.
-/

set_option autoImplicit false
namespace SymbolicRank
variable {F : Type} [Field F]

inductive Gate where
  | add | sub | mul | div
  deriving DecidableEq

def Gate.eval (op : Gate) (x y : F) : F :=
  match op with
  | .add => x + y
  | .sub => x - y
  | .mul => x * y
  | .div => x / y

class Height (F : Type) [Field F] where
  ht : F → ℕ
  zero : ht 0 ≤ 1
  one : ht 1 ≤ 1
  neg (a : F) : ht (-a) ≤ ht a
  inv (a : F) : ht a⁻¹ ≤ ht a + 1
  add (a b : F) : ht (a + b) ≤ ht a + ht b + 1
  sub (a b : F) : ht (a - b) ≤ ht a + ht b + 1
  mul (a b : F) : ht (a * b) ≤ ht a + ht b + 1
  div (a b : F) : ht (a / b) ≤ ht a + ht b + 1
  det {J : Type} [Fintype J] [DecidableEq J] (A : Matrix J J F) (B : ℕ) :
    (∀ i j, ht (A i j) ≤ B) → ht A.det ≤ 8 * (Fintype.card J + 1)^4 * (B + 1)

export Height (ht)

def trivialHeight (F : Type) [Field F] : Height F where
  ht := fun _ => 0
  zero := by decide
  one := by decide
  neg _ := Nat.le_refl 0
  inv _ := Nat.zero_le _
  add _ _ := Nat.zero_le _
  sub _ _ := Nat.zero_le _
  mul _ _ := Nat.zero_le _
  div _ _ := Nat.zero_le _
  det _ _ _ := Nat.zero_le _

end SymbolicRank
