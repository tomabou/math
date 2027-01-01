import FastLDMI.Blocking.Atom
import FastLDMI.MM.Program

/-! Typed notation for expressions over `Atom`. -/

namespace FastLDMI.Blocking.Root
open MM

structure Term (K : Type) [Field K] [DecidableEq K] (A B : Type) where
  val : A → B
  code : Atom K val

namespace Term
variable {K A B C : Type} [Field K] [DecidableEq K] {m n : ℕ}

def run (t : Term K A B) (x : A) := t.code.run x
def work (t : Term K A B) := t.code.work

theorem run_eq (t : Term K A B) (x : A) : t.run x = ⟨t.val x,t.work⟩ := t.code.run_eq x

def arg : Term K A A := ⟨id,.basic .arg⟩
def fst : Term K (A × B) A := ⟨Prod.fst,.basic .fst⟩
def snd : Term K (A × B) B := ⟨Prod.snd,.basic .snd⟩
def zero : Term K A K := ⟨fun _ => 0,.basic .zero⟩
def one : Term K A K := ⟨fun _ => 1,.basic .one⟩

def pair (u : Term K A B) (v : Term K A C) : Term K A (B × C) :=
  ⟨fun x => (u.val x,v.val x),.pair u.code v.code⟩
def pipe (u : Term K A B) (v : Term K B C) : Term K A C :=
  ⟨fun x => v.val (u.val x),.seq u.code v.code⟩
def up (u : Term K A B) : Term K (A × C) B := pipe fst u
def left (u : Term K A (B × C)) : Term K A B := u.pipe fst
def right (u : Term K A (B × C)) : Term K A C := u.pipe snd

def get (u : Term K A (Fin m → B)) (i : Term K A (Fin m)) : Term K A B :=
  ⟨fun x => u.val x (i.val x), .seq (pair u i).code (.basic .read)⟩
def cell (u : Term K A (Mat K m n)) (i : Term K A (Fin m)) (j : Term K A (Fin n)) :=
  (u.get i).get j
def tab (u : Term K (A × Fin m) B) : Term K A (Fin m → B) :=
  ⟨fun x i => u.val (x,i),.tab u.code⟩
def sum (u : Term K (A × Fin m) K) : Term K A K :=
  ⟨fun x => total fun i => u.val (x,i),.sum u.code⟩
def front (a b : Term K A B) (v : Term K A (Fin m → B)) (i : Term K A (Fin (m+2))) :
    Term K A B :=
  let t := a.pair (b.pair (v.pair i))
  ⟨fun x => frontTwo (t.val x),.seq t.code .front⟩

def add (a b : Term K A K) : Term K A K :=
  ⟨fun x => a.val x + b.val x,.seq (pair a b).code (.basic .add)⟩
def sub (a b : Term K A K) : Term K A K :=
  ⟨fun x => a.val x - b.val x,.seq (pair a b).code (.basic .sub)⟩
def mul (a b : Term K A K) : Term K A K :=
  ⟨fun x => a.val x * b.val x,.seq (pair a b).code (.basic .mul)⟩
def inv (a : Term K A K) : Term K A K :=
  ⟨fun x => (a.val x)⁻¹,.seq a.code .invert⟩
def nz (a : Term K A K) : Term K A Bool :=
  ⟨fun x => decide (a.val x ≠ 0),.seq a.code .neqZero⟩
def both (a b : Term K A Bool) : Term K A Bool :=
  ⟨fun x => a.val x && b.val x,.seq (pair a b).code .both⟩
def either (a b : Term K A Bool) : Term K A Bool :=
  ⟨fun x => a.val x || b.val x,.seq (pair a b).code .disj⟩
def neq (a b : Term K A (Fin m)) : Term K A Bool :=
  ⟨fun x => decide (a.val x ≠ b.val x),.seq (pair a b).code .neq⟩
def select (x : Term K A Bool) (a b : Term K A B) : Term K A B :=
  ⟨fun y => if x.val y then a.val y else b.val y,.seq (pair x (pair a b)).code .select⟩
def has (s : Term K A (List B)) : Term K A Bool :=
  ⟨fun x => !(s.val x).isEmpty,.seq (f := s.val) s.code .nonempty⟩

end Term
end FastLDMI.Blocking.Root
