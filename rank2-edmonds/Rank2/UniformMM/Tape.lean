import Rank2.Machine
import Mathlib.Data.Fin.Tuple.Basic

/-! Closed, first-order syntax for finite array circuits.

Unlike 'Code.tab', a table here carries the entire finite sequence of
programs in its syntax. The only addresses are literal ordinals. The
translation to 'Code' is for proof reuse. Evaluation can instead traverse the
sequence from left to right, appending to a vector of known length.
-/
set_option autoImplicit false
namespace Rank2.UniformMM

inductive Shape where
  | num
  | index
  | flag
  | arr (n : ℕ) (el : Shape)
  | pair (x y : Shape)

@[reducible] def Shape.w : Shape → Wire
  | .num => Scalar
  | .index => Index
  | .flag => Flag
  | .arr n el => Table (Fin n) el.w
  | .pair x y => Both x.w y.w

/-- A program emits one result, or the entries of a table under construction. -/
inductive Yield where
  | one (x : Shape)
  | rows (n : ℕ) (x : Shape)

inductive Tape : Shape → Yield → Type where
  | arg {A} : Tape A (.one A)
  | fst {A B} : Tape (.pair A B) (.one A)
  | snd {A B} : Tape (.pair A B) (.one B)
  | seq {A B C} (p : Tape A (.one B)) (q : Tape B (.one C)) : Tape A (.one C)
  | keep {A B C} (p : Tape A (.one B)) (q : Tape (.pair A B) (.one C)) : Tape A (.one C)
  | pair {A B C} (p : Tape A (.one B)) (q : Tape A (.one C)) :
      Tape A (.one (.pair B C))
  | zero {A} : Tape A (.one .num)
  | one {A} : Tape A (.one .num)
  | flag {A} (b : Bool) : Tape A (.one .flag)
  | number {A} (n : ℕ) : Tape A (.one .index)
  | plus {A} (p q : Tape A (.one .index)) : Tape A (.one .index)
  | minus {A} (p q : Tape A (.one .index)) : Tape A (.one .index)
  | le {A} (p q : Tape A (.one .index)) : Tape A (.one .flag)
  | isZero {A} (p : Tape A (.one .num)) : Tape A (.one .flag)
  | cond {A B} (p : Tape A (.one .flag)) (q r : Tape A (.one B)) : Tape A (.one B)
  | op {A} (o : Arith) (p q : Tape A (.one .num)) : Tape A (.one .num)
  | fetch {A B n} (p : Tape A (.one (.arr n B))) (i : Fin n) : Tape A (.one B)
  | nil {A B} : Tape A (.rows 0 B)
  | snoc {A B n} (ps : Tape A (.rows n B)) (q : Tape A (.one B)) : Tape A (.rows (n+1) B)
  | tab {A B n} (ps : Tape A (.rows n B)) : Tape A (.one (.arr n B))

namespace Tape

/-- Constructor and literal count, including both the read and its address. -/
def size {A : Shape} {Y : Yield} : Tape A Y → ℕ
  | .arg | .fst | .snd | .zero | .one | .number _ | .flag _ | .nil => 1
  | .seq p q | .pair p q | .op _ p q | .snoc p q => p.size + q.size + 1
  | .keep p q | .plus p q | .minus p q | .le p q => p.size + q.size + 1
  | .isZero p => p.size + 1
  | .cond p q r => p.size + q.size + r.size + 1
  | .fetch p _ => p.size + 2
  | .tab p => p.size + 1

@[reducible] def Target (A : Shape) : Yield → Type 1
  | .one B => Code A.w B.w
  | .rows n B => Fin n → Code A.w B.w

def code {A : Shape} {Y : Yield} : Tape A Y → Target A Y
  | .arg => Code.arg
  | .fst => Code.fst
  | .snd => Code.snd
  | .seq p q => Code.seq p.code q.code
  | .pair p q => Code.pair p.code q.code
  | .zero => Code.lit false
  | .keep p q => Code.keep p.code q.code
  | .one => Code.lit true
  | .flag b => Code.flag b
  | .number n => Code.number n
  | .plus p q => Code.plus p.code q.code
  | .minus p q => Code.minus p.code q.code
  | .le p q => Code.le p.code q.code
  | .isZero p => Code.isZero p.code
  | .cond p q r => Code.cond p.code q.code r.code
  | .op o p q => Code.op o p.code q.code
  | .fetch p i => Code.atIdx p.code i
  | .nil => fun i => Fin.elim0 i
  | .snoc ps q => Fin.lastCases q.code ps.code
  | .tab ps => Code.tab ps.code

end Tape
end Rank2.UniformMM

