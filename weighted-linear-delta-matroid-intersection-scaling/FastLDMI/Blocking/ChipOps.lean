import FastLDMI.Blocking.Chip
namespace FastLDMI.Blocking.Emit
open LDMI MM
variable {A B C D K X Y : Type} [Field K] [DecidableEq K] {n : ℕ}

namespace Chip

def atom {f : A → B} (p : Op K f) : Chip K A B := ⟨_,.atom p⟩

def arg : Chip K A A := atom .idOp
def fst : Chip K (A × B) A := atom .fstOp
def snd : Chip K (A × B) B := atom .sndOp
def init : Chip K A ℕ := atom .start
def zero : Chip K A K := atom .zero
def one : Chip K A K := atom .one
def empty : Chip K A (Option B) := atom .empty
def nil : Chip K A (List B) := atom .nil
def bit (b : Bool) : Chip K A Bool := atom (.bit b)
def src : Chip K A (Role B) := atom .src
def pair (p : Chip K A B) (q : Chip K A C) : Chip K A (B × C) := ⟨_,.pair p.code q.code⟩
def via (p : Chip K A B) (q : Chip K B C) : Chip K A C := ⟨_,.via p.code q.code⟩
def op {f : B → C} (p : Chip K A B) (u : Op K f) := p.via (atom u)
def left (p : Chip K A (B × C)) := p.via fst
def right (p : Chip K A (B × C)) := p.via snd
def up (p : Chip K A B) : Chip K (A × C) B := fst.via p
def bind (p : Chip K A B) (q : Chip K (A × B) C) := (arg.pair p).via q
def branch (p : Chip K A Bool) (q r : Chip K A B) : Chip K A B :=
  ⟨_,.branch p.code q.code r.code⟩
def opt (p : Chip K A (Option C)) (q : Chip K A B)
    (r : Chip K (A × C) B) : Chip K A B := ⟨_,.opt p.code q.code r.code⟩
def sum (p : Chip K A (C ⊕ D)) (q : Chip K (A × C) B)
    (r : Chip K (A × D) B) : Chip K A B := ⟨_,.sum p.code q.code r.code⟩
def role (p : Chip K A (Role C)) (q : Chip K A B)
    (r : Chip K (A × ℕ) B) (s : Chip K (A × ℕ × Option C) B) : Chip K A B :=
  ⟨_,.role p.code q.code r.code s.code⟩

def push (p : Chip K A B) (q : Chip K A (List B)) := (p.pair q).op .push
def some (p : Chip K A B) := p.op .present
def inl (p : Chip K A B) : Chip K A (B ⊕ C) := p.op .l
def inr (p : Chip K A C) : Chip K A (B ⊕ C) := p.op .r
def enter (p : Chip K A ℕ) : Chip K A (Role C) := p.op .enter
def leave (p : Chip K A ℕ) (q : Chip K A (Option B)) := (p.pair q).op .leave
def same [DecidableEq X] (p : Chip K A X) (x : Axis X) (q : Chip K A X) :=
  (p.pair q).op (.eq x)
def read (p : Chip K A (X → B)) (x : Axis X) (q : Chip K A X) :=
  (p.pair q).op (.read x)
def check [DecidableEq X] (p : Chip K A (Finset X)) (x : Axis X) (q : Chip K A X) :=
  (p.pair q).op (.check x)
def count (p : Chip K A (Finset X)) (x : Axis X) := p.op (.count x)

def neg (p : Chip K A Bool) := p.op .neg
def inc (p : Chip K A ℕ) := p.op .inc
def cast (p : Chip K A ℕ) := p.op .cast
def nat (p : Chip K A ℤ) := p.op .nat
def rank (p : Chip K A (Fin n)) := p.op .rank
def zeroTest (p : Chip K A K) := p.op .zeroTest
def both (p q : Chip K A Bool) := (p.pair q).op .both
def any (p q : Chip K A Bool) := (p.pair q).op .any
def plus (p q : Chip K A ℕ) := (p.pair q).op .plus
def sub (p q : Chip K A ℕ) := (p.pair q).op .sub
def lt (p q : Chip K A ℕ) := (p.pair q).op .lt
def eqNat (p q : Chip K A ℕ) := (p.pair q).op .eqNat
def addZ (p q : Chip K A ℤ) := (p.pair q).op .addZ
def subZ (p q : Chip K A ℤ) := (p.pair q).op .subZ
def eqZ (p q : Chip K A ℤ) := (p.pair q).op .eqZ
def ltZ (p q : Chip K A ℤ) := (p.pair q).op .ltZ
def add (p q : Chip K A K) := (p.pair q).op .add
def minus (p q : Chip K A K) := (p.pair q).op .minus
def times (p q : Chip K A K) := (p.pair q).op .times
def idx (p : Chip K A ℕ) : Chip K A (Option (Fin n)) := p.op .fin
def twice (p : Chip K A ℤ) := p.addZ p

def localAxis (n : ℕ) : Axis (Fin n) := .fin n ⟨0,0,0,0⟩

def get (p : Chip K A (Fin n → B)) (i : Chip K A (Fin n)) := p.read (localAxis _) i
def eqIdx (p q : Chip K A (Fin n)) := p.same (localAxis _) q

end Chip
end FastLDMI.Blocking.Emit
