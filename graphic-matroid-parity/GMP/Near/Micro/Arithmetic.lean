import GMP.Near.Micro.Table
import GMP.Near.Fixed.Compile

/-!
# Explicit arithmetic for short strings

Exponentiation below is implemented by repeated multiplication.
Digit extraction consists of a division and a remainder following
that computation.
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit

variable {X Y Z : Type} {w : X → ℕ}

namespace Code

def left {f : X → Y} (p : Code w f) (W : Type) :
    Code (fun x : X × W => w x.1) (fun x => f x.1) :=
  ⟨fun x => p.run x.1,checkedLeft p.checked,fun _ => p.value _,
    p.time.change Prod.fst (fun _ => le_rfl)⟩

def map {f : X → Y} {g : Y → Z} (p : Code w f) (q : Formula Bit g) :
    Code w (fun x => g (f x)) :=
  p.after (Formula.focus (h := fun z : X × Y => z.2) (.snd .arg) q)

variable {a b : X → ℕ}

def number (w : X → ℕ) (n : ℕ) : Code w (fun _ => n) :=
  fixed _ (.pure .index (.lit .index n))

def add (p : Code w a) (q : Code w b) : Code w (fun x => a x+b x) :=
  (p.both q).map (g := fun y => y.1+y.2) (by fixed_formula)

def sub (p : Code w a) (q : Code w b) : Code w (fun x => a x-b x) :=
  (p.both q).map (g := fun y => y.1-y.2) (by fixed_formula)

def mul (p : Code w a) (q : Code w b) : Code w (fun x => a x*b x) :=
  (p.both q).map (g := fun y => y.1*y.2) (by fixed_formula)

def div (p : Code w a) (q : Code w b) : Code w (fun x => a x/b x) :=
  (p.both q).map (g := fun y => y.1/y.2) (by fixed_formula)

def mod (p : Code w a) (q : Code w b) : Code w (fun x => a x%b x) :=
  (p.both q).map (g := fun y => y.1%y.2) (by fixed_formula)

def pow (p : Code w a) (q : Code w b) (h : Poly w b) : Code w (fun x => a x^b x) := by
  let z : Code (fun u : X × ℕ × ℕ => w u.1) (fun u => u.2.2) :=
    fixed _ (by fixed_formula)
  let step := z.mul (p.left (ℕ × ℕ))
  refine (q.loop h (number w 1) step).cast ?_
  intro x
  dsimp only
  induction (b x) with
  | zero => exact (Nat.pow_zero _).symm
  | succ n ih => rw [sweep,ih,Nat.pow_succ]

def digit {i : X → ℕ} (p : Code w a) (q : Code w b) (idx : Code w i) (h : Poly w i) :
    Code w (fun x => a x/b x^i x%b x) :=
  (p.div (q.pow idx h)).mod q

end Code

end GMP.Near.Micro
