import FastLDMI.Blocking.Core

/-! Typed combinators for a sparse-array instruction block. -/

namespace FastLDMI.Blocking.Sparse
open MM

structure Step (K : Type) [Field K] [DecidableEq K] (n : ℕ) (A B : Type) where
  val : A → B
  code : Core K n val

namespace Step
variable {K A B C D : Type} [Field K] [DecidableEq K] {n : ℕ}

def run (p : Step K n A B) (x : A) := p.code.run x
def size (p : Step K n A B) := p.code.size
def fee (n : ℕ) := Core.fee n

theorem value (p : Step K n A B) (x : A) : (p.run x).value = p.val x := (p.code.spec x).1
theorem cost (p : Step K n A B) (x : A) : (p.run x).cost ≤ p.size * fee n := (p.code.spec x).2

def atom {f : A → B} (l : Leaf K n f) : Step K n A B := ⟨_,.atom l⟩
def arg : Step K n A A := atom .arg
def fst : Step K n (A × B) A := atom .first
def snd : Step K n (A × B) B := atom .second
def zero : Step K n A K := atom .zero
def one : Step K n A K := atom .one
def init : Step K n A ℕ := atom .start
def extent : Step K n A ℕ := atom .extent
def bit (b : Bool) : Step K n A Bool := atom (.bit b)
def empty : Step K n A (Option B) := atom .empty
def nil : Step K n A (List B) := atom .nil

def pair (p : Step K n A B) (q : Step K n A C) : Step K n A (B × C) :=
  ⟨_,.pair p.code q.code⟩
def via (p : Step K n A B) (q : Step K n B C) : Step K n A C :=
  ⟨_,.seq p.code q.code⟩
def up (p : Step K n A B) : Step K n (A × C) B := fst.via p
def left (p : Step K n A (B × C)) := p.via fst
def right (p : Step K n A (B × C)) := p.via snd
def bind (p : Step K n A B) (q : Step K n (A × B) C) := (arg.pair p).via q

def cases (p : Step K n A Bool) (q r : Step K n A B) : Step K n A B :=
  ⟨_,.branch p.code q.code r.code⟩
def opt (p : Step K n A (Option B)) (q : Step K n A C)
    (r : Step K n (A × B) C) : Step K n A C := ⟨_,.opt p.code q.code r.code⟩
def list (p : Step K n A (List B)) (q : Step K n A C)
    (r : Step K n (A × B × List B) C) : Step K n A C := ⟨_,.list p.code q.code r.code⟩
def push (p : Step K n A B) (q : Step K n A (List B)) : Step K n A (List B) :=
  (p.pair q).via (atom .cons)
def get (p : Step K n A (Fin n → B)) (i : Step K n A (Fin n)) : Step K n A B :=
  (p.pair i).via (atom .read)
def set (p : Step K n A (Fin n → B)) (i : Step K n A (Fin n)) (q : Step K n A B) :
    Step K n A (Fin n → B) := (p.pair (i.pair q)).via (atom .write)
def locate (p : Step K n A (Store (Fin n) K)) (i : Step K n A (Fin n)) :
    Step K n A (Fin n × K) := (p.pair i).via (atom .locate)
def some (p : Step K n A (B)) : Step K n A (Option B) := p.via (atom .some)
def fill (p : Step K n A (B)) : Step K n A (Fin n → B) := p.via (atom .fill)
def zeroTest (p : Step K n A (K)) : Step K n A (Bool) := p.via (atom .zeroTest)
def inc (p : Step K n A (ℕ)) : Step K n A (ℕ) := p.via (atom .inc)
def rank (p : Step K n A (Fin n)) : Step K n A (ℕ) := p.via (atom .rank)
def make (p : Step K n A (ℕ)) : Step K n A (Option (Fin n)) := p.via (atom .make)
def index (p : Step K n A (ℕ)) : Step K n A (ℤ) := p.via (atom .index)
def scalar (p : Step K n A (ℤ)) : Step K n A (ℕ) := p.via (atom .scalar)
def neg (p : Step K n A (Bool)) : Step K n A (Bool) := p.via (atom .neg)
def plus (p q : Step K n A (K)) : Step K n A (K) := (p.pair q).via (atom .plus)
def minus (p q : Step K n A (K)) : Step K n A (K) := (p.pair q).via (atom .minus)
def times (p q : Step K n A (K)) : Step K n A (K) := (p.pair q).via (atom .times)
def divide (p q : Step K n A (K)) : Step K n A (K) := (p.pair q).via (atom .divide)
def add (p q : Step K n A (ℕ)) : Step K n A (ℕ) := (p.pair q).via (atom .add)
def sub (p q : Step K n A (ℕ)) : Step K n A (ℕ) := (p.pair q).via (atom .sub)
def le (p q : Step K n A (ℕ)) : Step K n A (Bool) := (p.pair q).via (atom .le)
def same (p q : Step K n A (Fin n)) : Step K n A (Bool) := (p.pair q).via (atom .same)
def increase (p q : Step K n A (ℤ)) : Step K n A (ℤ) := (p.pair q).via (atom .increase)
def decrease (p q : Step K n A (ℤ)) : Step K n A (ℤ) := (p.pair q).via (atom .decrease)
def before (p q : Step K n A (ℤ)) : Step K n A (Bool) := (p.pair q).via (atom .before)
def both (p q : Step K n A (Bool)) : Step K n A (Bool) := (p.pair q).via (atom .both)
def either (p q : Step K n A (Bool)) : Step K n A (Bool) := (p.pair q).via (atom .either)

def equal (p q : Step K n A K) := (p.minus q).zeroTest
def nz (p : Step K n A K) := p.zeroTest.neg
def first? (p : Step K n A (List B)) := p.list empty snd.left.some

end Step
end FastLDMI.Blocking.Sparse
