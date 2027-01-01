import FastLDMI.Numeric.Code.Core

/-!
# Constructors for numerical programs

Packaging the bound with the typed code allows local definitions to be
combined without manually duplicating cost expressions.
-/

namespace FastLDMI.Numeric.Machine

open Finset

variable {A B C : Type} {n m t : ℕ}

structure Prog (f : A → B) where
  bound : ℕ
  code : Code bound f

namespace Prog

variable {f : A → B}

def time (p : Prog f) (x : A) := p.code.time x

theorem time_le (p : Prog f) (x : A) : p.time x ≤ p.bound := p.code.time_le x

def cast {g : A → B} (p : Prog f) (e : ∀ x, f x = g x) : Prog g :=
  ⟨p.bound,p.code.asFunction e⟩

def atom (op : Atom f) : Prog f := ⟨_,.atom op⟩

def copy : Prog (@id A) := atom .copy

def left : Prog (@Prod.fst A B) := atom .left

def right : Prog (@Prod.snd A B) := atom .right

def pair {g : A → C} (p : Prog f) (q : Prog g) : Prog (fun x => (f x,g x)) :=
  ⟨_,.pair p.code q.code⟩

def seq {g : B → C} (p : Prog f) (q : Prog g) : Prog (fun x => g (f x)) :=
  ⟨_,.seq p.code q.code⟩

def bind {g : A × B → C} (p : Prog f) (q : Prog g) : Prog (fun x => g (x,f x)) :=
  ⟨_,.bind p.code q.code⟩

def lift (p : Prog f) : Prog (fun x : A × C => f x.1) := left.seq p

def fst {z : A → B × C} (p : Prog z) : Prog (fun x => (z x).1) := p.seq left

def snd {z : A → B × C} (p : Prog z) : Prog (fun x => (z x).2) := p.seq right

def branch {p : A → Prop} [DecidablePred p] {g : A → B}
    (test : Prog (fun x => decide (p x))) (a : Prog f) (b : Prog g) :
    Prog (fun x => if p x then f x else g x) :=
  cast (f:=fun x => if decide (p x) then f x else g x)
    ⟨_,.branch test.code a.code b.code⟩ (fun _ => by simp)

def option {g : A → Option C} {h : A × C → B}
    (test : Prog g) (a : Prog f) (b : Prog h) :
    Prog (fun x => match g x with | none => f x | some y => h (x,y)) :=
  ⟨_,.option test.code a.code b.code⟩

def table (m : ℕ) {g : A × Fin m → B} (p : Prog g) :
    Prog (fun x i => g (x,i)) := ⟨_,.table m p.code⟩

def mask (m : ℕ) {p : A × Fin m → Prop} [DecidablePred p]
    (test : Prog (fun z => decide (p z))) :
    Prog (fun x => univ.filter (fun i => p (x,i))) :=
  cast (f:=fun x => univ.filter (fun i => decide (p (x,i)) = true))
    ⟨_,.mask m test.code⟩ (fun _ => by simp)

def forward (m : ℕ) {g : (A × Fin m) × B → B} (p : Prog f) (q : Prog g) :
    Prog (fun x => (List.finRange m).foldl (fun y i => g ((x,i),y)) (f x)) :=
  ⟨_,.forward m p.code q.code⟩

def backward (m : ℕ) {g : (A × Fin m) × B → B} (p : Prog f) (q : Prog g) :
    Prog (fun x => (List.finRange m).foldr (fun i y => g ((x,i),y)) (f x)) :=
  ⟨_,.backward m p.code q.code⟩

def tree {v w : A → Mask m} {l r : A → Fin m → Fin m} {s : A → Fin m → Bool}
    {u : A → Fin m → Fin m → Bool} {p : A → Fin t → Fin m} {n : A → Fin m → ℕ}
    (a : Prog v) (b : Prog w) (c : Prog l) (d : Prog r)
    (e : Prog s) (f : Prog u) (g : Prog p) (h : Prog n) :
    Prog (fun x => Tree.mk (v x) (w x) (l x) (r x) (s x) (u x) (p x) (n x)) :=
  ⟨_,.tree a.code b.code c.code d.code e.code f.code g.code h.code⟩

def low (k : ℕ) (small : k ≤ 256 := by decide) : Prog (fun _ : A => k) :=
  atom (.low k small)

def flag (b : Bool) : Prog (fun _ : A => b) := atom (.flag b)

def tag (r : Rule) : Prog (fun _ : A => r) := atom (.tag r)

def read {g : A → Fin m → B} {i : A → Fin m} (p : Prog g) (q : Prog i) :
    Prog (fun x => g x (i x)) := (p.pair q).seq (atom .read)

def member {s : A → Mask m} {i : A → Fin m} (p : Prog s) (q : Prog i) :
    Prog (fun x => decide (i x ∈ s x)) := (p.pair q).seq (atom .test)

def eq [DecidableEq B] {g : A → B} (kind : Scalar B) (p : Prog f) (q : Prog g) :
    Prog (fun x => decide (f x = g x)) := (p.pair q).seq (atom (.eq kind))

def plus {f g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x + g x) := (p.pair q).seq (atom .plus)

def minus {f g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x - g x) := (p.pair q).seq (atom .minus)

def times {f g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => f x * g x) := (p.pair q).seq (atom .times)

def le {f g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => decide (f x ≤ g x)) := (p.pair q).seq (atom .le)

def lt {f g : A → ℕ} (p : Prog f) (q : Prog g) :
    Prog (fun x => decide (f x < g x)) := (p.pair q).seq (atom .lt)

def both {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (a : Prog (fun x => decide (p x))) (b : Prog (fun x => decide (q x))) :
    Prog (fun x => decide (p x ∧ q x)) :=
  ((a.pair b).seq (atom .and)).cast (fun _ => by simp)

def either {p q : A → Prop} [DecidablePred p] [DecidablePred q]
    (a : Prog (fun x => decide (p x))) (b : Prog (fun x => decide (q x))) :
    Prog (fun x => decide (p x ∨ q x)) :=
  ((a.pair b).seq (atom .or)).cast (fun _ => by simp)

def neg {p : A → Prop} [DecidablePred p] (a : Prog (fun x => decide (p x))) :
    Prog (fun x => decide (¬ p x)) :=
  (a.seq (atom .not)).cast (fun _ => by simp)

def xor {p q : A → Bool} (a : Prog p) (b : Prog q) :
    Prog (fun x => Bool.xor (p x) (q x)) := (a.pair b).seq (atom .xor)

def some (p : Prog f) : Prog (fun x => Option.some (f x)) := p.seq (atom .some)

def none : Prog (fun _ : A => (Option.none : Option B)) := atom .none

variable {u : A → HeapTree t m} (p : Prog u)

def verts : Prog (fun x => (u x).verts) := p.seq (atom .verts)
def edges : Prog (fun x => (u x).edges) := p.seq (atom .edges)
def src : Prog (fun x => (u x).src) := p.seq (atom .src)
def dst : Prog (fun x => (u x).dst) := p.seq (atom .dst)
def shade : Prog (fun x => (u x).shade) := p.seq (atom .shade)
def side : Prog (fun x => (u x).side) := p.seq (atom .side)
def pos : Prog (fun x => (u x).pos) := p.seq (atom .pos)
def len : Prog (fun x => (u x).len) := p.seq (atom .len)

end Prog
end FastLDMI.Numeric.Machine
