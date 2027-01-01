import FastLDMI.MM.Operation

/-! Derived elimination instructions with their denotations. Every field
of `Expr` is tied to closed `Op` syntax, including all matrix operations. -/

namespace FastLDMI.MM.Schur
open Matrix

structure Expr (F : Type) [Field F] [DecidableEq F] (A B : Type) where
  val : A → B
  code : Op F val

namespace Expr
variable {F A B C : Type} [Field F] [DecidableEq F] {m n k u v L : ℕ}

def run (p : Expr F A B) (s : Seed) (x : A) := p.code.run s x

def work (p : Expr F A B) (s : Seed) := p.code.work s

theorem run_eq {s : Seed} (hs : Good s) (p : Expr F A B) (x : A) :
    p.run s x = ⟨p.val x, p.work s⟩ := p.code.run_eq hs x

def arg : Expr F A A := ⟨id,.basic .arg⟩
def fst : Expr F (A × B) A := ⟨Prod.fst,.basic .fst⟩
def snd : Expr F (A × B) B := ⟨Prod.snd,.basic .snd⟩
def zero : Expr F A F := ⟨fun _ => 0,.basic .zero⟩
def one : Expr F A F := ⟨fun _ => 1,.basic .one⟩

def pair (u : Expr F A B) (v : Expr F A C) : Expr F A (B × C) :=
  ⟨fun x => (u.val x,v.val x),.pair u.code v.code⟩

def pipe (u : Expr F A B) (v : Expr F B C) : Expr F A C :=
  ⟨fun x => v.val (u.val x),.seq u.code v.code⟩

def up (u : Expr F A B) : Expr F (A × C) B := pipe fst u
def left (u : Expr F A (B × C)) : Expr F A B := u.pipe fst
def right (u : Expr F A (B × C)) : Expr F A C := u.pipe snd

def read (p : Expr F A (Fin m → B)) (i : Expr F A (Fin m)) : Expr F A B :=
  ⟨fun x => p.val x (i.val x),.seq (pair p i).code (.basic .read)⟩

def cell (p : Expr F A (Rect F m n)) (i : Expr F A (Fin m)) (j : Expr F A (Fin n)) :
    Expr F A F :=
  let a : Expr F A (Fin n → F) :=
    ⟨fun x => p.val x (i.val x),.seq (pair p i).code (.basic .read)⟩
  a.read j

def add (p q : Expr F A F) : Expr F A F :=
  ⟨fun x => p.val x + q.val x,.seq (pair p q).code (.basic .add)⟩

def sub (p q : Expr F A F) : Expr F A F :=
  ⟨fun x => p.val x - q.val x,.seq (pair p q).code (.basic .sub)⟩

def invert (p : Expr F A F) : Expr F A F :=
  ⟨fun x => (p.val x)⁻¹,.seq p.code .invert⟩

def nonzero (p : Expr F A F) : Expr F A Bool :=
  ⟨fun x => decide (p.val x ≠ 0),.seq p.code .nonzero⟩

def same (i j : Expr F A (Fin n)) : Expr F A Bool :=
  ⟨fun x => decide (i.val x = j.val x),.seq (pair i j).code .same⟩

def both (p q : Expr F A Bool) : Expr F A Bool :=
  ⟨fun x => p.val x && q.val x,.seq (pair p q).code .both⟩

def tag (x : Expr F A Bool) (p : Bool) : Expr F A Bool :=
  ⟨fun a => decide (p = x.val a),.seq x.code (.tag p)⟩

def pick (x : Expr F A Bool) (u v : Expr F A F) : Expr F A F :=
  ⟨fun a => if x.val a then u.val a else v.val a,.seq (x.pair (u.pair v)).code .pick⟩

def embed (i : Expr F A (Fin n)) (p : Bool) : Expr F A (Fin (n+n)) :=
  ⟨fun x => atHalf p (i.val x),.seq i.code (.embed p)⟩

def separate (i : Expr F A (Fin (n+n))) : Expr F A (Bool × Fin n) :=
  ⟨fun x => splitHalf (i.val x),.seq i.code .separate⟩

def tab (p : Expr F (A × Fin m) B) : Expr F A (Fin m → B) :=
  ⟨fun x i => p.val (x,i),.tab p.code⟩

def matrix (p : Expr F ((A × Fin m) × Fin n) F) : Expr F A (Rect F m n) :=
  ⟨fun x => Matrix.of fun i j => p.val ((x,i),j),.tab (.tab p.code)⟩

def multiply (p : Expr F A (Rect F m k)) (q : Expr F A (Rect F k n))
    (hl : 0 < L) (hm : m ≤ L) (hn : n ≤ L) (hk : k ≤ L) : Expr F A (Rect F m n) :=
  ⟨fun x => p.val x * q.val x,.seq (p.pair q).code (.product hl hm hn hk)⟩

def times (p q : Expr F A (Sq F n)) (hn : 0 < n) : Expr F A (Sq F n) :=
  p.multiply q hn le_rfl le_rfl le_rfl

def plus : Expr F (Sq F n × Sq F n) (Sq F n) :=
  matrix <| (fst.up.up.cell snd.up snd).add (snd.up.up.cell snd.up snd)

def minus : Expr F (Sq F n × Sq F n) (Sq F n) :=
  matrix <| (fst.up.up.cell snd.up snd).sub (snd.up.up.cell snd.up snd)

def zeros : Expr F A (Sq F n) := matrix zero
def eye : Expr F A (Sq F n) := matrix ((same snd.up snd).pick one zero)

def selectBlock (p q : Bool) : Expr F (Sq F (n+n)) (Sq F n) :=
  matrix <| arg.up.up.cell (snd.up.embed p) (snd.embed q)

def placeBlock (p q : Bool) : Expr F (Sq F n) (Sq F (n+n)) :=
  let i := separate (F := F) (n := n) (A := (Sq F n × Fin (n+n)) × Fin (n+n)) snd.up
  let j := separate (F := F) (n := n) (A := (Sq F n × Fin (n+n)) × Fin (n+n)) snd
  matrix <| ((i.left.tag p).both (j.left.tag q)).pick (arg.up.up.cell i.right j.right) zero

def resize (u v : ℕ) : Expr F (Rect F m n) (Rect F u v) :=
  let p := Program.resize (F := F) (m := m) (n := n) (.extent u) (.extent v) .arg
  ⟨fun x => Matrix.of (p.val x), .basic p.code⟩

def diagonal : Expr F (Sq F n) (Fin n → Bool) :=
  tab (arg.up.cell snd snd).nonzero

def countBits : Expr F (Fin n → Bool) ℕ :=
  let p : Expr F ((Fin n → Bool) × Fin n) Bool := fst.read snd
  ⟨fun x => total fun i => if x i then 1 else 0,.sum (.seq p.code .bit)⟩

def allBits : Expr F (Fin n → Bool) Bool :=
  let size : Expr F (Fin n → Bool) ℕ :=
    ⟨fun _ => n, .seq (.basic (.extent n)) .length⟩
  ⟨fun x => decide (countBits.val (F := F) x = n), .seq (pair countBits size).code .equal⟩

end Expr
end FastLDMI.MM.Schur
