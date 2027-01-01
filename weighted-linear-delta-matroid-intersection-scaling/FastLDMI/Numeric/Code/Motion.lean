import FastLDMI.Numeric.Code.Arrays

/-!
# Programs for bounds and actual endpoint increments

At a common unit step the increment vector is just the indicator of the
selected positions. All other step sizes are obtained by a physical width
trial after tabulating incident capacities.
-/

namespace FastLDMI.Numeric.Machine.Prog

variable {A : Type} {t m : ℕ} {B : A → HeapTree t m}
    {P : A → Mask m} {d : A → Fin m → ℕ} {c : A → Option ℕ}

def limits (p : Prog B) (u : Prog c) :
    Prog (fun x => (B x).limit (c x) (List.finRange m)) :=
  table m (limit p.lift u.lift right)

def units (a : Prog P) :
    Prog (fun x v => if v ∈ P x then 1 else 0) :=
  table m (branch (a.lift.member right) (low 1) (low 0))

def shorten (p : Prog B) (w : Prog d) :
    Prog (fun x => (B x).shorten (d x)) :=
  tree p.verts p.edges p.src p.dst p.shade p.side p.pos
    (table m (minus (p.len.lift.read right)
      (plus (w.lift.read (p.src.lift.read right)) (w.lift.read (p.dst.lift.read right)))))

def prices (p : Prog B) (w : Prog d) :
    Prog (fun x => (B x).prices (d x)) :=
  table t ((w.lift.read (p.pos.lift.read right)).seq (atom .integer))

def move (t m : ℕ) :=
  let p := left (A:=HeapTree t m) (B:=Fin m → ℕ)
  pair (shorten p right) (prices p right)

def ceilings (t m : ℕ) :=
  limits (left (A:=HeapTree t m) (B:=Option ℕ)) right

def unitStep (m : ℕ) := units (copy (A:=Mask m))

def count (t : ℕ) := card (copy (A:=Mask t))

end FastLDMI.Numeric.Machine.Prog
