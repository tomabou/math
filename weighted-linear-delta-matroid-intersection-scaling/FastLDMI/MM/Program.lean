import FastLDMI.MM.Code

/-! Typed expressions. These are abbreviations for trees of `Code`, with
their value functions exposed for rewriting. -/

namespace FastLDMI.MM

abbrev Mat (F : Type) (m n : Nat) := Fin m → Fin n → F
abbrev Tensor (F : Type) (r m n : Nat) := Fin r → Mat F m n
abbrev Tables (F : Type) (a b c r : Nat) :=
  Tensor F r a c × Tensor F r c b × Tensor F r a b
abbrev Inputs (F : Type) (m n k : Nat) := Mat F m k × Mat F k n

structure Program (F : Type) [Zero F] [One F] [Add F] [Sub F] [Mul F] (A B : Type) where
  val : A → B
  code : Code F val

namespace Program

variable {F A B D : Type} [Zero F] [One F] [Add F] [Sub F] [Mul F]
variable {m n a b c h : Nat}

def run (p : Program F A B) (x : A) := p.code.run x

def work (p : Program F A B) := p.code.work

theorem run_eq (p : Program F A B) (x : A) : p.run x = ⟨p.val x,p.work⟩ :=
  p.code.run_eq x

def arg : Program F A A := ⟨id,.arg⟩
def fst : Program F (A × B) A := ⟨Prod.fst,.fst⟩
def snd : Program F (A × B) B := ⟨Prod.snd,.snd⟩
def zero : Program F A F := ⟨fun _ => 0,.zero⟩
def one : Program F A F := ⟨fun _ => 1,.one⟩
def extent (m : Nat) : Program F A (Bound m) := ⟨fun _ => Bound.given m,.extent m⟩

def pair (u : Program F A B) (v : Program F A D) : Program F A (B × D) :=
  ⟨fun x => (u.val x,v.val x),.pair u.code v.code⟩

def pipe (u : Program F A B) (v : Program F B D) : Program F A D :=
  ⟨fun x => v.val (u.val x),.seq u.code v.code⟩

def up (u : Program F A B) : Program F (A × D) B := pipe fst u
def left (u : Program F A (B × D)) : Program F A B := u.pipe fst
def right (u : Program F A (B × D)) : Program F A D := u.pipe snd

def add (u v : Program F A F) : Program F A F :=
  ⟨fun x => u.val x + v.val x, .seq (pair u v).code .add⟩

def sub (u v : Program F A F) : Program F A F :=
  ⟨fun x => u.val x - v.val x, .seq (pair u v).code .sub⟩

def mul (u v : Program F A F) : Program F A F :=
  ⟨fun x => u.val x * v.val x, .seq (pair u v).code .mul⟩

def get (u : Program F A (Fin m → B)) (i : Program F A (Fin m)) : Program F A B :=
  ⟨fun x => u.val x (i.val x), .seq (pair u i).code .read⟩

def safe (u : Program F A (Fin m → B)) (i : Program F A (Fin n)) (d : Program F A B) :
    Program F A B :=
  ⟨fun x => clipped (u.val x,i.val x,d.val x), .seq (pair u (pair i d)).code .clip⟩

def digit (u : Program F A (Fin (a^h))) (v : Program F A (Fin a)) :
    Program F A (Fin (a^(h+1))) :=
  ⟨fun x => join (u.val x,v.val x), .seq (pair u v).code .joinIdx⟩

def hi (u : Program F A (Fin (a^(h+1)))) : Program F A (Fin (a^h)) :=
  ⟨fun x => high (u.val x),.seq u.code .highIdx⟩

def lo (u : Program F A (Fin (a^(h+1)))) : Program F A (Fin a) :=
  ⟨fun x => low (u.val x),.seq u.code .lowIdx⟩

def rows (s : Program F A (Stack a b c h)) : Program F A (Bound (a^h)) :=
  ⟨fun x => (s.val x).rows,.seq s.code .rows⟩

def cols (s : Program F A (Stack a b c h)) : Program F A (Bound (b^h)) :=
  ⟨fun x => (s.val x).cols,.seq s.code .cols⟩

def mid (s : Program F A (Stack a b c h)) : Program F A (Bound (c^h)) :=
  ⟨fun x => (s.val x).mid,.seq s.code .mid⟩

def prev (s : Program F A (Stack a b c (h+1))) : Program F A (Stack a b c h) :=
  ⟨fun x => (s.val x).parent,.seq s.code .parent⟩

def tip (s : Program F A (Stack a b c 0)) : Program F A (Fin 1) :=
  ⟨fun x => (s.val x).tipIndex,.seq s.code .tipIndex⟩

def tab (d : Program F A (Bound m)) (u : Program F (A × Fin m) B) :
    Program F A (Fin m → B) :=
  ⟨fun x i => u.val (x,i), .tab d.code u.code⟩

def sum (d : Program F A (Bound m)) (u : Program F (A × Fin m) F) :
    Program F A F :=
  ⟨fun x => total fun i => u.val (x,i), .sum d.code u.code⟩

def pack (u : Fin m → Program F A B) : Program F A (Fin m → B) :=
  ⟨fun x i => (u i).val x,.pack (f := fun i => (u i).val) fun i => (u i).code⟩

def tab2 (d : Program F A (Bound m)) (e : Program F A (Bound n))
    (u : Program F ((A × Fin m) × Fin n) F) : Program F A (Mat F m n) :=
  tab d (tab e.up u)

def sum2 (d : Program F A (Bound m)) (e : Program F A (Bound n))
    (u : Program F ((A × Fin m) × Fin n) F) : Program F A F :=
  sum d (sum e.up u)

def cell (p : Program F A (Mat F m n)) (i : Program F A (Fin m)) (j : Program F A (Fin n)) :
    Program F A F := (p.get i).get j

def coef {r : Nat} (p : Program F A (Tensor F r m n)) (t : Program F A (Fin r))
    (i : Program F A (Fin m)) (j : Program F A (Fin n)) : Program F A F :=
  (p.get t).cell i j

end Program
end FastLDMI.MM
