import FastLDMI.Micro.Run

/-! Syntax for scalar and array expressions. -/
open LDMI Matrix
namespace FastLDMI.Micro.Code
open Star Scan Motion
variable {V K A B C J I : Type} [Field K] [DecidableEq K]
  {n m r z : ℕ} {f : A → B} {g : A → C} {h : A → J}

def input (K A : Type) [Field K] [DecidableEq K] : Code K 1 (@id A) := .atom .copy
def left (K A B : Type) [Field K] [DecidableEq K] :
    Code K 1 (@Prod.fst A B) := .atom (.left (A := A) (B := B))
def right (K A B : Type) [Field K] [DecidableEq K] :
    Code K 1 (@Prod.snd A B) := .atom (.right (A := A) (B := B))

def fst (p : Code K n f) (J : Type) : Code K (1+n+1) (fun x : A × J => f x.1) :=
  .seq (left K A J) p
def snd (p : Code K n f) (J : Type) : Code K (1+n+1) (fun x : J × A => f x.2) :=
  .seq (right K J A) p

def use {g : B → C} (p : Code K n f) (t : Atom K g) := p.seq (.atom t)
def binary {k : B × C → J} (p : Code K n f) (q : Code K m g) (t : Atom K k) :=
  (p.pair q).use t

def first {f : A → B × C} (p : Code K n f) := p.use .left
def last {f : A → B × C} (p : Code K n f) := p.use .right

def atIdx {f : A → V → B} {i : A → V} (p : Code K n f) (d : Axis V) (q : Code K m i) :=
  p.binary q (.read d)

def mem [DecidableEq V] {f : A → Finset V} {i : A → V} (p : Code K n f)
    (d : Axis V) (q : Code K m i) := p.binary q (.test d)

def entry {f : A → Matrix I J K} {i : A → I} {j : A → J}
    (p : Code K n f) (d : Axis I) (e : Axis J) (q : Code K m i) (w : Code K r j) :=
  ((p.use .rows).atIdx d q).atIdx e w

def index [DecidableEq V] {i j : A → V} (p : Code K n i) (d : Axis V) (q : Code K m j) :=
  p.binary q (.eq d)
def negate {i : A → Bool} (p : Code K n i) := p.use .not
def conj {i j : A → Bool} (p : Code K n i) (q : Code K m j) := p.binary q .both
def disj {i j : A → Bool} (p : Code K n i) (q : Code K m j) := p.binary q .either
def inl (p : Code K n f) (T : Type) := p.use (.inl (B := T))
def inr (p : Code K n f) (T : Type) := p.use (.inr (A := T))

def sub {i j : A → K} (p : Code K n i) (q : Code K m j) := p.binary q .minus
def add {i j : A → K} (p : Code K n i) (q : Code K m j) := p.binary q .plus
def mul {i j : A → K} (p : Code K n i) (q : Code K m j) := p.binary q .times
def div {i j : A → K} (p : Code K n i) (q : Code K m j) :
    Code K (n+m+2+3+1) (fun x => i x / j x) :=
  (p.binary q .divide).asFunction fun x => by split <;> simp_all
def nz {i : A → K} (p : Code K n i) := (p.use .isZero).negate

def sum {i j : A → ℤ} (p : Code K n i) (q : Code K m j) := p.binary q .sum
def sign {i : A → ℤ} (p : Code K n i) := p.use .sign
def diff {i j : A → ℤ} (p : Code K n i) (q : Code K m j) := p.binary q .diff
def times {i j : A → ℤ} (p : Code K n i) (q : Code K m j) := p.binary q .product
def le {i j : A → ℤ} (p : Code K n i) (q : Code K m j) := p.binary q .le
def lt {i j : A → ℤ} (p : Code K n i) (q : Code K m j) := p.binary q .lt
def same {i j : A → ℤ} (p : Code K n i) (q : Code K m j) := p.binary q .same

def small (K A : Type) [Field K] [DecidableEq K] (z : ℕ) (p : z ≤ 256) :
    Code K 1 (fun _ : A => (z : ℤ)) := .atom (.small z p)
def zero (K A : Type) [Field K] [DecidableEq K] :
    Code K 1 (fun _ : A => (0 : K)) := .atom .zero
def one (K A : Type) [Field K] [DecidableEq K] :
    Code K 1 (fun _ : A => (1 : K)) := .atom .one
def tag {s : A → State V K} {i : A → V} (p : Code K n s) (d : Axis V) (q : Code K m i) :=
  (p.use .tags).atIdx d q
def stateKind {s : A → State V K} {i : A → V} (p : Code K n s) (d : Axis V) (q : Code K m i) :=
  (p.use .kinds).atIdx d (p.tag d q)
def group {s : A → Decision V K} {i : A → V} (p : Code K n s) (d : Axis V) (q : Code K m i) :=
  (p.use .group).atIdx d q
def mode {s : A → Decision V K} {i : A → V} (p : Code K n s) (d : Axis V) (q : Code K m i) :=
  (p.use .mode).atIdx d q
def row {s : A → Decision V K} {i : A → V} (p : Code K n s) (d : Axis V) (q : Code K m i) :=
  (p.use .label).atIdx d q

end FastLDMI.Micro.Code
