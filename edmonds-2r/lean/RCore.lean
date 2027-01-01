import UCore
import Mathlib.Tactic.Eqns

/-!
# The index and array language

A controller is a finite syntax tree. Its only external argument is a
tuple of dimensions. Words carry indices, scalar addresses, pairs of
handles or an indexed array of handles. No word holds a field element.
There is no equality test for compound data and there is no primitive
that traverses an array. The array is immutable in the semantics. Push
writes a single fresh entry of its output buffer.

The forgetful interpretation below retains field gates, tests and loop
transitions. The fully costed interpretation also counts the elementary
operations inside expressions.
-/
set_option autoImplicit false
namespace SymbolicRank.Indexed
open Uniform

inductive Word where
  | num (n : ℕ)
  | wire (a : Slot)
  | pair (a b : Word)
  | vec (xs : Array Word)
  deriving Inhabited

namespace Word
def nat : Word → ℕ | .num n => n | _ => 0
def bool (v : Word) := decide (v.nat ≠ 0)
def slot : Word → Slot | .wire a => a | _ => 0
def fst : Word → Word | .pair a _ => a | _ => .num 0
def snd : Word → Word | .pair _ b => b | _ => .num 0
def data : Word → Array Word | .vec a => a | _ => #[]
def flag (b : Bool) := num b.toNat
def atIdx (v : Word) (i : ℕ) := (v.data[i]?).getD (.wire 0)
def push (v a : Word) := vec (v.data.push a)
@[simp] theorem bool_flag (b : Bool) : (flag b).bool = b := by cases b <;> decide
end Word

/-- All scalar arithmetic is separate from the operations on index words. -/
inductive Prim where
  | fst | snd | pair | add | sub | mul | quot | rem | eq | lt
  | land | lor | lnot | get | push | size | cell | kind | pos
  deriving DecidableEq

def Prim.compute (op : Prim) (x y : Word) : Word :=
  match op with
  | .fst => x.fst
  | .snd => x.snd
  | .pair => .pair x y
  | .add => .num (x.nat + y.nat)
  | .sub => .num (x.nat - y.nat)
  | .mul => .num (x.nat * y.nat)
  | .quot => .num (x.nat / y.nat)
  | .rem => .num (x.nat % y.nat)
  | .eq => .flag (decide (x.nat = y.nat))
  | .lt => .flag (decide (x.nat < y.nat))
  | .land => .flag (x.bool && y.bool)
  | .lor => .flag (x.bool || y.bool)
  | .lnot => .flag (!x.bool)
  | .get => x.atIdx y.nat
  | .push => x.push y
  | .size => .num x.data.size
  | .cell => .wire (.cell x.nat)
  | .kind => .num (match x.slot with | .zero => 0 | .one => 1 | .cell _ => 2)
  | .pos => .num (match x.slot with | .cell i => i | _ => 0)

/-- Index expressions have only bounded literals. Larger values must
be computed from the argument and earlier results. -/
inductive TermTree where
  | arg
  | lit (n : Fin 128)
  | zero
  | one
  | empty
  | apply (op : Prim) (x y : TermTree)
  | select (b x y : TermTree)
  | compose (x y : TermTree)

namespace TermTree

def eval : TermTree → Word → Word
  | .arg, x => x
  | .lit n, _ => .num n.val
  | .zero, _ => .wire 0
  | .one, _ => .wire 1
  | .empty, _ => .vec #[]
  | .apply op a b, x => op.compute (a.eval x) (b.eval x)
  | .select b a c, x => if (b.eval x).bool then a.eval x else c.eval x
  | .compose f g, x => f.eval (g.eval x)

/-- A fixed bound on the instruction count of one expression. -/
def factor : TermTree → ℕ
  | .arg | .lit _ | .zero | .one | .empty => 1
  | .apply _ a b => 1 + a.factor + b.factor
  | .select b a c => 2 + b.factor + max a.factor c.factor
  | .compose f g => 1 + g.factor + f.factor

end TermTree

/-- Every term carries the exact structural bound of its syntax tree.
The constructors can reuse subexpressions without recounting their nodes. -/
structure Term where
  tree : TermTree
  factor : ℕ
  factor_eq : factor = tree.factor

namespace Term

def arg : Term := ⟨.arg,1,rfl⟩
def lit (n : Fin 128) : Term := ⟨.lit n,1,rfl⟩
def zero : Term := ⟨.zero,1,rfl⟩
def one : Term := ⟨.one,1,rfl⟩
def empty : Term := ⟨.empty,1,rfl⟩

def apply (op : Prim) (a b : Term) : Term :=
  ⟨.apply op a.tree b.tree, 1 + a.factor + b.factor,
    by rw [TermTree.factor, a.factor_eq, b.factor_eq]⟩

def select (b a c : Term) : Term :=
  ⟨.select b.tree a.tree c.tree, 2 + b.factor + max a.factor c.factor,
    by rw [TermTree.factor, b.factor_eq, a.factor_eq, c.factor_eq]⟩

def compose (f g : Term) : Term :=
  ⟨.compose f.tree g.tree, 1 + g.factor + f.factor,
    by rw [TermTree.factor, g.factor_eq, f.factor_eq]⟩

/-- The interpreter consults only the original expression. -/
def eval (t : Term) (x : Word) := t.tree.eval x

theorem eval_arg (x : Word) : arg.eval x = x := rfl
theorem eval_lit (n : Fin 128) (x : Word) : (lit n).eval x = .num n.val := rfl
theorem eval_zero (x : Word) : zero.eval x = .wire 0 := rfl
theorem eval_one (x : Word) : one.eval x = .wire 1 := rfl
theorem eval_empty (x : Word) : empty.eval x = .vec #[] := rfl

theorem eval_apply (op : Prim) (a b : Term) (x : Word) :
    (apply op a b).eval x = op.compute (a.eval x) (b.eval x) := rfl

theorem eval_select (b a c : Term) (x : Word) :
    (select b a c).eval x = if (b.eval x).bool then a.eval x else c.eval x := rfl

theorem eval_compose (f g : Term) (x : Word) : (compose f g).eval x = f.eval (g.eval x) := rfl

attribute [eqns eval_arg eval_lit eval_zero eval_one eval_empty eval_apply eval_select
  eval_compose] eval

end Term

/-- Finite, first-order, bounded pseudocode. Bind passes the previous
environment together with the result. The loop body sees an environment,
a remaining counter and its state. It returns a tag and either the next
state (false) or an early result (true). -/
inductive Cmd where
  | ret (x : Term)
  | gate (op : Gate) (a b : Term)
  | test (a : Term)
  | visit
  | bind (a b : Cmd)
  | branch (x : Term) (a b : Cmd)
  | loop (count start : Term) (body finish : Cmd)
  | call (input : Term) (sub : Cmd)

namespace Cmd

def unroll (body finish : Word → Job Word) (env : Word) : ℕ → Word → Job Word
  | 0, s => finish (.pair env s)
  | k+1, s => do
    let _ ← Job.visit
    let next ← body (.pair env (.pair (.num k) s))
    if next.fst.bool then return next.snd
    else unroll body finish env k next.snd

def erase : Cmd → Word → Job Word
  | .ret x, env => pure (x.eval env)
  | .gate op a b, env =>
    .gate op (a.eval env).slot (b.eval env).slot (fun w => .ret (.wire w))
  | .test a, env => .test (a.eval env).slot (fun b => .ret (.flag b))
  | .visit, _ => .advance (fun _ => .ret (.num 0))
  | .bind a b, env => do
    let x ← a.erase env
    b.erase (.pair env x)
  | .branch t a b, env => if (t.eval env).bool then a.erase env else b.erase env
  | .loop n s b f, env => unroll b.erase f.erase env (n.eval env).nat (s.eval env)
  | .call t c, env => c.erase (t.eval env)

end Cmd
end SymbolicRank.Indexed
