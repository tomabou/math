import FastLDMI.Scan.Code.Run

/-!
# Combinators for scalar expressions in the scan
-/
open LDMI
namespace FastLDMI.Scan.Machine.Code
open Star
variable {V K A B C J : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {n m r z : ℕ} {f : A → B} {g : A → C} {h : A → J}

def input (d : Axis V) (K A : Type) [Field K] [DecidableEq K] :
    Code d K 1 (@id A) := .atom .copy

def left (d : Axis V) (K A B : Type) [Field K] [DecidableEq K] :
    Code d K 1 (@Prod.fst A B) := .atom (.left (A := A) (B := B))
def right (d : Axis V) (K A B : Type) [Field K] [DecidableEq K] :
    Code d K 1 (@Prod.snd A B) := .atom (.right (A := A) (B := B))

def first (p : Code d K n f) (J : Type) : Code d K (1+n+1) (fun x : A × J => f x.1) :=
  .seq (left d K A J) p
def last (p : Code d K n f) (J : Type) : Code d K (1+n+1) (fun x : J × A => f x.2) :=
  .seq (right d K J A) p

def use {g : B → C} (p : Code d K n f) (t : Atom V K g) := p.seq (.atom t)
def binary {k : B × C → J} (p : Code d K n f) (q : Code d K m g) (t : Atom V K k) :=
  (p.pair q).use t
def atIdx {f : A → V → B} {i : A → V} (p : Code d K n f) (q : Code d K m i) :=
  p.binary q .read

def index {i j : A → V} (p : Code d K n i) (q : Code d K m j) := p.binary q .indexEq
def less {i j : A → ℕ} (p : Code d K n i) (q : Code d K m j) := p.binary q .less
def negate {i : A → Bool} (p : Code d K n i) := p.use .not
def conj {i j : A → Bool} (p : Code d K n i) (q : Code d K m j) := p.binary q .both
def disj {i j : A → Bool} (p : Code d K n i) (q : Code d K m j) := p.binary q .either
def neq {i j : A → V} (p : Code d K n i) (q : Code d K m j) := (p.index q).negate
def pos {i : A → ℕ} (p : Code d K n i) := (atom (A := A) (d := d) (K := K) .init).less p

def sub {i j : A → K} (p : Code d K n i) (q : Code d K m j) := p.binary q .minus
def mul {i j : A → K} (p : Code d K n i) (q : Code d K m j) := p.binary q .times

def div {i j : A → K} (p : Code d K n i) (q : Code d K m j) :
    Code d K (n+m+2+3+1) (fun x => i x / j x) :=
  (p.binary q .quotient).asFunction fun x => by split <;> simp_all

def nz {i : A → K} (p : Code d K n i) := (p.use .isZero).negate

def getD {f : A → Option B} {g : A → B} (p : Code d K n f) (q : Code d K m g) :
    Code d K (n+3+m+1) (fun x => (f x).getD (g x)) :=
  (p.option q (.atom .right)).asFunction fun x => by cases f x <;> rfl

variable {s : A → State V K} {i j : A → V} {a : A → Option V} {e : A → Data V K}

def tag (p : Code d K n s) (q : Code d K m i) := (p.use .tags).atIdx q
def stamp (p : Code d K n s) (q : Code d K m i) := (p.use .stamps).atIdx q
def seen (p : Code d K n s) (q : Code d K m i) := (p.use .flags).atIdx q
def side (p : Code d K n s) (q : Code d K m i) := (p.use .sides).atIdx q
def coeff (p : Code d K n s) (q : Code d K m i) := (p.use .coefficients).atIdx q
def parent (p : Code d K n s) (q : Code d K m i) := (p.use .parents).atIdx (p.tag q)
def mode (p : Code d K n s) (q : Code d K m i) := (p.use .kinds).atIdx (p.tag q)
def hub (p : Code d K n e) (q : Code d K m i) := (p.use .hub).atIdx q
def entry (p : Code d K n e) (q : Code d K m i) (t : Code d K r j) :=
  ((p.use .table).atIdx q).atIdx t

def rank (p : Code d K n s) (q : Code d K m a) :
    Code d K (m+3+3+(1+n+1+2+1+4)) (fun x => (s x).rank (a x)) :=
  (q.option (use (atom .init) .inc) ((p.first V).stamp (right d K A V))).asFunction
    fun x => by cases a x <;> rfl

def born (p : Code d K n s) (q : Code d K m i) := p.rank (p.parent q)

end FastLDMI.Scan.Machine.Code
