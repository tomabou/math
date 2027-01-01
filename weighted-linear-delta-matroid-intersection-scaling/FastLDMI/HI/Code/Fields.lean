import FastLDMI.HI.Code.Cell

/-! # Projections and scalar expression combinators -/
namespace FastLDMI.HI.Code.Cell
open LDMI Sum Finset
variable {T I R K A B C U : Type} [Field K] [DecidableEq K]
    {z : Schedule T I R} {n m l : ℕ}
    {f : A → B} {g : A → C} {h : A → U}

def input (z : Schedule T I R) (K A : Type) [Field K] [DecidableEq K] :
    Cell z K (@id A) 1 := .op .copy

def left (z : Schedule T I R) (K A B : Type) [Field K] [DecidableEq K] :
    Cell z K (@Prod.fst A B) 1 := .op .left

def right (z : Schedule T I R) (K A B : Type) [Field K] [DecidableEq K] :
    Cell z K (@Prod.snd A B) 1 := .op .right

def use {k : B → C} (p : Cell z K f n) (a : Atom z K k) := p.seq (.op a)
def binary {k : B × C → U} (p : Cell z K f n) (q : Cell z K g m) (a : Atom z K k) :=
  (p.pair q).use a

def first (p : Cell z K f n) (C : Type) := (left z K A C).seq p
def last (p : Cell z K f n) (C : Type) := (right z K C A).seq p

def fst {s : A → B × C} (p : Cell z K s n) := p.use .left
def snd {s : A → B × C} (p : Cell z K s n) := p.use .right

def letIn {k : A × B → U} (p : Cell z K f n) (q : Cell z K k m) :=
  ((input z K A).pair p).seq q

def not {f : A → Prop} (p : Cell z K f n) := p.use .not
def and {f g : A → Prop} (p : Cell z K f n) (q : Cell z K g m) := p.binary q .both
def or {f g : A → Prop} (p : Cell z K f n) (q : Cell z K g m) := p.binary q .either
def xor {f g : A → Prop} (p : Cell z K f n) (q : Cell z K g m) := p.binary q .xor
def isEq {g : A → B} (p : Cell z K f n) (q : Cell z K g m) (r : Lane T I R B) :=
  p.binary q (.eq r)
def has {s : A → Finset U} (p : Cell z K s n) (q : Cell z K h m) (r : Lane T I R U) :=
  p.binary q (.bit r)
def count {s : A → Finset U} (p : Cell z K s n) (r : Lane T I R U) := p.use (.count r)

variable {x y : A → V T I R} {s : A → Board T I R K}

def eqV (p : Cell z K x n) (q : Cell z K y m) := p.isEq q .vertex
def hasV {u : A → Finset (V T I R)} (p : Cell z K u n) (q : Cell z K x m) := p.has q .vertex
def get {r : A → V T I R → B} (p : Cell z K r n) (q : Cell z K x m) (v : Element T I R B) :=
  p.binary q (.get v)
def rank (p : Cell z K s n) (q : Cell z K x m) := (p.use .ranks).get q .number
def level (p : Cell z K s n) (q : Cell z K x m) := (p.use .levels).get q .number
def mask (p : Cell z K s n) (q : Cell z K x m) := (p.use .masks).get q .mask
def owner (p : Cell z K s n) (q : Cell z K x m) := (p.use .owner).get q .vertex
def parent (p : Cell z K s n) (q : Cell z K x m) := (p.use .parent).get q .vertex
def assigned (p : Cell z K s n) (q : Cell z K x m) := (p.use .assigned).hasV q
def entry {r : A → Mat (V T I R) K} (p : Cell z K r n) (q : Cell z K x m) (t : Cell z K y l) :=
  p.binary (q.pair t) .entry
def cell (p : Cell z K s n) (q : Cell z K x m) (t : Cell z K y l) :=
  (p.use .table).entry q t

def asRoot {i : A → T} (p : Cell z K i n) :=
  p.use (.inL (B := (I ⊕ R) ⊕ (I ⊕ R)))
def asFst {i : A → I} (p : Cell z K i n) :=
  ((p.use (.inL (B := R))).use (.inL (B := I ⊕ R))).use (.inR (A := T))
def asSnd {i : A → I} (p : Cell z K i n) :=
  ((p.use (.inL (B := R))).use (.inR (A := I ⊕ R))).use (.inR (A := T))
def asBud {i : A → R} (p : Cell z K i n) :=
  ((p.use (.inR (A := I))).use (.inL (B := I ⊕ R))).use (.inR (A := T))
def asTip {i : A → R} (p : Cell z K i n) :=
  ((p.use (.inR (A := I))).use (.inR (A := I ⊕ R))).use (.inR (A := T))

def div {f g : A → K} (p : Cell z K f n) (q : Cell z K g m) :
    Cell z K (fun x => f x / g x) (n+m+2+3+1) :=
  (p.binary q .div).cast (by intro x; split <;> simp_all)
def inv {f : A → K} (p : Cell z K f n) : Cell z K (fun x => (f x)⁻¹) (n+3+1) :=
  (p.use .inv).cast (by intro x; split <;> simp_all)

end FastLDMI.HI.Code.Cell
