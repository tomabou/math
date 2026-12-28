import GMP.Execution.Table

/-!
# Syntax of traced expressions

Only scalar observations can survive an expression. The expression
cannot iterate, construct a table, take ownership of an array or quote
an arbitrary function at a chosen price.
-/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

inductive Index : Type → Type
  | lt : Index Bool
  | le : Index Bool
  | eq : Index Bool
  | add : Index ℕ
  | sub : Index ℕ
  | mul : Index ℕ
  | div : Index ℕ
  | mod : Index ℕ

def Index.run : Index Y → ℕ → ℕ → Log Y
  | .lt, x, y => op .compare (decide (x < y))
  | .le, x, y => op .compare (decide (x ≤ y))
  | .eq, x, y => op .compare (decide (x = y))
  | .add, x, y => op .arithmetic (x + y)
  | .sub, x, y => op .arithmetic (x - y)
  | .mul, x, y => op .arithmetic (x * y)
  | .div, x, y => op .arithmetic (x / y)
  | .mod, x, y => op .arithmetic (x % y)

inductive Arithmetic where
  | add | sub | mul | div

def Arithmetic.run : Arithmetic → F → F → Log F
  | .add, x, y => op .field (x + y)
  | .sub, x, y => op .field (x - y)
  | .mul, x, y => op .field (x * y)
  | .div, x, y => op .field (x / y)

inductive Term (F : Type) : Type → Type → Type 1
  | value {X Y : Type} {p : X → Y} : Scalar F Y → View F p → Term F X Y
  | idx {X Y : Type} {p q : X → ℕ} : Index Y → View F p → View F q → Term F X Y
  | field {X : Type} {p q : X → F} : Arithmetic → View F p → View F q → Term F X F
  | zero {X : Type} {p : X → F} : View F p → Term F X Bool
  | neg {X : Type} {p : X → Bool} : View F p → Term F X Bool
  | conj {X : Type} {p q : X → Bool} : View F p → View F q → Term F X Bool
  | disj {X : Type} {p q : X → Bool} : View F p → View F q → Term F X Bool
  | read {X Y : Type} {p : X → Array Y} {i : X → ℕ} {d : X → Y} :
      Scalar F Y → View F p → View F i → View F d → Term F X Y
  | sparse : Term F (Sparse × ℕ) ℕ
  | size {X Y : Type} {p : X → Array Y} : View F p → Term F X ℕ
  | branch {X Y : Type} : Term F X Bool → Term F X Y → Term F X Y → Term F X Y
  | bind {X Y Z : Type} : Term F X Y → Term F (X × Y) Z → Term F X Z
  | input {X Y Z : Type} {p : X → Y} : View F p → Term F Y Z → Term F X Z

def Term.eval {X Y : Type} : Term F X Y → X → Log Y
  | @Term.value _ _ _ p _ _, x => pureVal (p x)
  | @Term.idx _ _ _ p q f _ _, x => f.run (p x) (q x)
  | @Term.field _ _ p q f _ _, x => f.run (p x) (q x)
  | @Term.zero _ _ p _, x => op .zeroTest (decide (p x = 0))
  | @Term.neg _ _ p _, x => op .logic (!p x)
  | @Term.conj _ _ p q _ _, x => op .logic (p x && q x)
  | @Term.disj _ _ p q _ _, x => op .logic (p x || q x)
  | @Term.read _ _ _ p i d _ _ _ _, x => op .load ((p x)[i x]?.getD (d x))
  | .sparse, x => Table.read x
  | @Term.size _ _ _ p _, x => op .load (p x).size
  | .branch b p q, x => choose (b.eval x) (fun _ => p.eval x) (fun _ => q.eval x)
  | .bind p q, x => join (p.eval x) (fun y => q.eval (x,y))
  | @Term.input _ _ _ _ p _ q, x => q.eval (p x)

end GMP.Execution
