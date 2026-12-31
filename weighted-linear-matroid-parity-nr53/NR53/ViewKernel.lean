import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Nat.Basic

/-! A finite expression for reading a cell from a factored table. The only iteration construct is scalar summation along a supplied width. All operands of choose are evaluated and then one is selected. -/
set_option autoImplicit false
namespace NR53
variable {F : Type} [Field F] [DecidableEq F]

inductive Chip (F : Type) : Type → Type → Type 1 where
  | var {X} : Chip F X X
  | left {X Y} : Chip F (X × Y) X
  | right {X Y} : Chip F (X × Y) Y
  | seq {X Y Z} (a : Chip F X Y) (b : Chip F Y Z) : Chip F X Z
  | pair {X Y Z} (a : Chip F X Y) (b : Chip F X Z) : Chip F X (Y × Z)
  | pick {Y} : Chip F (Bool × Y × Y) Y
  | num {X} (a : ℕ) : Chip F X ℕ
  | int {X} (a : ℤ) : Chip F X ℤ
  | lit {X} (a : F) : Chip F X F
  | bit {X} (a : Bool) : Chip F X Bool
  | read {Y} : Chip F ((ℕ → Y) × ℕ) Y
  | plus : Chip F (F × F) F
  | minus : Chip F (F × F) F
  | product : Chip F (F × F) F
  | invMul : Chip F (F × F) F
  | zeroTest : Chip F F Bool
  | sumInt : Chip F (ℤ × ℤ) ℤ
  | sameInt : Chip F (ℤ × ℤ) Bool
  | less : Chip F (ℕ × ℕ) Bool
  | sameNat : Chip F (ℕ × ℕ) Bool
  | inc : Chip F (ℕ × ℕ) ℕ
  | dec : Chip F (ℕ × ℕ) ℕ
  | total {X} (a : Chip F (X × ℕ) F) : Chip F X F

namespace Chip

def linearSum (f : ℕ → F) : ℕ → F
  | 0 => 0
  | i+1 => linearSum f i + f i

def eval (w : ℕ) : {A B : Type} → Chip F A B → A → B
  | _,_,.var,x => x
  | _,_,.left,x => x.1
  | _,_,.right,x => x.2
  | _,_,.seq a b,x => b.eval w (a.eval w x)
  | _,_,.pair a b,x => (a.eval w x,b.eval w x)
  | _,_,.pick,x => if x.1 then x.2.1 else x.2.2
  | _,_,.num a,_ => a
  | _,_,.int a,_ => a
  | _,_,.lit a,_ => a
  | _,_,.bit a,_ => a
  | _,_,.read,x => x.1 x.2
  | _,_,.plus,x => x.1+x.2
  | _,_,.minus,x => x.1-x.2
  | _,_,.product,x => x.1*x.2
  | _,_,.invMul,x => if x.2 = 0 then 0 else x.1/x.2
  | _,_,.zeroTest,x => decide (x = 0)
  | _,_,.sumInt,x => x.1+x.2
  | _,_,.sameInt,x => decide (x.1 = x.2)
  | _,_,.less,x => decide (x.1 < x.2)
  | _,_,.sameNat,x => decide (x.1 = x.2)
  | _,_,.inc,x => x.1+x.2
  | _,_,.dec,x => x.1-x.2
  | _,_,.total a,x => linearSum (fun i => a.eval w (x,i)) w

def charge (w : ℕ) : {A B : Type} → Chip F A B → ℕ
  | _,_,.var | _,_,.left | _,_,.right => 0
  | _,_,.seq a b | _,_,.pair a b => a.charge w + b.charge w
  | _,_,.total a => 2 + w * (a.charge w + 3)
  | _,_,.invMul => 2
  | _,_,.sameInt => 3
  | _,_,_ => 1

end Chip

end NR53
