import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Nat.Basic

/-!
# Unit-cost arithmetic and comparison pseudocode

An evaluation returns its result and the number of operations together.
The syntax checker in GMP.Time.Checked restricts these semantic functions
to uniform code. A raw pair, a user-supplied cost or a function on an
entire array is not by itself a program.

Indices, flags, field entries and individual buffer elements are scalars.
An array edit is a single change to the current copy. Creating a new
copy costs a loop. An out-of-range read returns a default and an
out-of-range write has no effect.
-/

namespace GMP.Cost

abbrev Run (α : Type) := α × ℕ

variable {α β : Type}

/-- Returning a previously computed value or a reference. -/
def ret (x : α) : Run α := (x,0)

/-- The extra operation assigns the intermediate result. -/
def bind (a : Run α) (f : α → Run β) : Run β :=
  let b := f a.1
  (b.1, a.2 + b.2 + 1)

/-- Only the selected branch is evaluated. -/
def branch (b : Run Bool) (yes no : Unit → Run α) : Run α :=
  let z := if b.1 then yes () else no ()
  (z.1, b.2 + z.2 + 1)

def read (a : Array α) (i : ℕ) (d : α) : Run α := (a[i]?.getD d, 1)
def write (a : Array α) (i : ℕ) (v : α) : Run (Array α) := (a.setIfInBounds i v, 1)
def size (a : Array α) : Run ℕ := (a.size, 1)

/-- One indexed write and loop control at each initialized position. -/
def alloc (n : ℕ) (d : α) : Run (Array α) := (Array.replicate n d, 1 + 3*n)

def neg (b : Bool) : Run Bool := (!b,1)
def conj (b c : Bool) : Run Bool := (b && c,1)
def disj (b c : Bool) : Run Bool := (b || c,1)
def lt (i j : ℕ) : Run Bool := (decide (i < j),1)
def le (i j : ℕ) : Run Bool := (decide (i ≤ j),1)
def eq (i j : ℕ) : Run Bool := (decide (i = j),1)
def add (i j : ℕ) : Run ℕ := (i + j,1)
def sub (i j : ℕ) : Run ℕ := (i - j,1)
def mul (i j : ℕ) : Run ℕ := (i * j,1)
def div (i j : ℕ) : Run ℕ := (i / j,1)
def mod (i j : ℕ) : Run ℕ := (i % j,1)

variable {F : Type} [Field F]

def fadd (x y : F) : Run F := (x + y,1)
def fsub (x y : F) : Run F := (x - y,1)
def fmul (x y : F) : Run F := (x * y,1)
def fdiv (x y : F) : Run F := (x / y,1)
def isZero [DecidableEq F] (x : F) : Run Bool := (decide (x = 0),1)

/-- One guard and an increment per iteration. A final guard costs one. -/
def loopFrom (body : ℕ → α → Run α) : ℕ → ℕ → α → Run α
  | 0, _, s => (s,1)
  | n+1, i, s =>
    let a := body i s
    let z := loopFrom body n (i+1) a.1
    (z.1, a.2 + 2 + z.2)

def loop (bound : ℕ) (body : ℕ → α → Run α) (s : α) : Run α :=
  loopFrom body bound 0 s

/-- An early exit pays for a successful guard and a flag test. Each
continuing iteration also pays for its increment. -/
def untilFrom (body : ℕ → α → Run (α × Bool)) : ℕ → ℕ → α → Run α
  | 0, _, s => (s,1)
  | n+1, i, s =>
    let a := body i s
    if a.1.2 then (a.1.1, a.2 + 2)
    else
      let z := untilFrom body n (i+1) a.1.1
      (z.1, a.2 + 3 + z.2)

def repeatUntil (bound : ℕ) (body : ℕ → α → Run (α × Bool)) (s : α) : Run α :=
  untilFrom body bound 0 s

@[simp] theorem bind_val (a : Run α) (f : α → Run β) : (bind a f).1 = (f a.1).1 := rfl
@[simp] theorem bind_cost (a : Run α) (f : α → Run β) :
    (bind a f).2 = a.2 + (f a.1).2 + 1 := rfl

@[simp] theorem loop_zero (body : ℕ → α → Run α) (s : α) : loop 0 body s = (s,1) := rfl
@[simp] theorem repeatUntil_zero (body : ℕ → α → Run (α × Bool)) (s : α) :
    repeatUntil 0 body s = (s,1) := rfl

theorem loopFrom_succ (body : ℕ → α → Run α) (n i : ℕ) (s : α) :
    loopFrom body (n+1) i s =
      let a := loopFrom body n i s
      let b := body (i+n) a.1
      (b.1,a.2+b.2+2) := by
  induction n generalizing i s with
  | zero =>
    simp only [loopFrom,Nat.add_zero,Prod.mk.injEq,true_and]
    omega
  | succ n ih =>
    rw [loopFrom,ih]
    rw [loopFrom]
    simp only [show i+1+n = i+(n+1) by omega,Prod.mk.injEq,true_and]
    omega

theorem loop_succ (body : ℕ → α → Run α) (n : ℕ) (s : α) :
    loop (n+1) body s =
      let a := loop n body s
      let b := body n a.1
      (b.1,a.2+b.2+2) := by
  unfold loop
  rw [loopFrom_succ,Nat.zero_add]

end GMP.Cost
