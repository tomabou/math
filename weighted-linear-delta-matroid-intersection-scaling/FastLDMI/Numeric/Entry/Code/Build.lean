import FastLDMI.Numeric.Entry.Code.Expr

/-!
# Constructors for charged scalar expressions
-/

open Sum

namespace FastLDMI.Numeric.Entry.Code

open LDMI

variable {A B C D K : Type} [Field K] {m n : ℕ}

def indices (m n : ℕ) : Key (Axes (Fin m) (Fin n)) :=
  .sum (.ix m) (.sum (.ix n) (.ix n))

namespace Expr

def here (A : Type) : Expr K (@id A) := .atom .iden
def l {f : A → B × C} (p : Expr K f) : Expr K (fun x => (f x).1) :=
  .seq p (.atom .left)

def r {f : A → B × C} (p : Expr K f) : Expr K (fun x => (f x).2) :=
  .seq p (.atom .right)

def get {f : A → B → C} {g : A → B} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => f x (g x)) :=
  .seq (.pair p q) (.atom .read)

def lookup {f : A → B → C → D} {g : A → B} {h : A → C}
    (p : Expr K f) (q : Expr K g) (u : Expr K h) : Expr K (fun x => f x (g x) (h x)) :=
  (p.get q).get u

def test {f : A → Mask m} {g : A → Fin m} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => decide (g x ∈ f x)) := .seq (.pair p q) (.atom .member)

def eq [DecidableEq B] {f g : A → B} (p : Expr K f) (q : Expr K g) (k : Key B) :
    Expr K (fun x => decide (f x = g x)) :=
  .same inferInstance k p q

def inL {f : A → B} (p : Expr K f) : Expr K (fun x => inl (β:=C) (f x)) :=
  .seq p (.atom .l)

def inR {f : A → C} (p : Expr K f) : Expr K (fun x => inr (α:=B) (f x)) :=
  .seq p (.atom .r)

def dispatch {f : A → B ⊕ C} {g : B → D} {h : C → D}
    (p : Expr K f) (a : Expr K g) (b : Expr K h) :
    Expr K (fun x => Sum.elim g h (f x)) :=
  .either p (.seq (.atom .right) a) (.seq (.atom .right) b)

def choose {p : A → Prop} [DecidablePred p] {f g : A → B}
    (t : Expr K (fun x => decide (p x))) (a : Expr K f) (b : Expr K g) :
    Expr K (fun x => if p x then f x else g x) :=
  .correct (.branch t a b) (fun _ => by simp)

def const (n : ℕ) (h : n ≤ 2 := by decide) : Expr K (fun _ : A => (n : ℤ)) :=
  .atom (.constant n h)

def plus {f g : A → ℤ} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => f x + g x) := .seq (.pair p q) (.atom .plus)
def minus {f g : A → ℤ} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => f x - g x) := .seq (.pair p q) (.atom .minus)
def times {f g : A → ℤ} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => f x * g x) := .seq (.pair p q) (.atom .times)
def sub {f g : A → K} (p : Expr K f) (q : Expr K g) :
    Expr K (fun x => f x - g x) := .seq (.pair p q) (.atom .sub)

def one (A : Type) : Expr K (fun _ : A => (1 : K)) := .atom .one
def zero (A : Type) : Expr K (fun _ : A => (0 : K)) := .atom .zero

def minusOne (A : Type) : Expr K (fun _ : A => (-1 : K)) :=
  .seq (.one _) (.atom .neg)

def useLeft {f : A → B} (p : Expr K f) (C : Type) : Expr K (fun x : A × C => f x.1) :=
  .seq (.atom .left) p

def useRight {f : A → B} (p : Expr K f) (C : Type) : Expr K (fun x : C × A => f x.2) :=
  .seq (.atom .right) p

def firstColumn (m : ℕ) :
    Expr K (fun i : Fin m => (inl i : Fin m ⊕ Fin m)) := .atom .l

end Expr

/-- The branch slots and two terminal copies of each real label. -/
def width (m i : ℕ) := m+m+(i+i)

def halves (m : ℕ) : Fin (m+m) ≃ Fin m ⊕ Fin m := finSumFinEquiv.symm

def forCarry (m i : ℕ) :
    Fin (width m i) ≃ Axes (Fin m ⊕ Fin m) (Fin i) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (halves m) (halves i))

def forSign (m i : ℕ) :
    Fin (width m i) ≃ ((Fin m ⊕ Fin m) ⊕ Fin (2*i)) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (halves m) (finCongr (by omega)))

namespace Expr

def carrying (m i : ℕ) : Expr K (fun j => forCarry m i j) := by
  have f : Expr K (fun x : Fin (width m i) =>
      (finSumFinEquiv (m:=m+m) (n:=i+i)).symm x) := .unpack
  refine .correct (.dispatch f (inL (.unpack (m:=m) (n:=m))) (inR (.unpack (m:=i) (n:=i)))) ?_
  intro x
  simp only [forCarry,Equiv.trans_apply]
  cases (finSumFinEquiv (m:=m+m) (n:=i+i)).symm x <;> rfl

def signing (m i : ℕ) : Expr K (fun j => forSign m i j) := by
  have f : Expr K (fun x : Fin (width m i) =>
      (finSumFinEquiv (m:=m+m) (n:=i+i)).symm x) := .unpack
  have g : Expr K (Fin.cast (show i+i = 2*i by omega)) := .atom (.coord _)
  refine .correct (.dispatch f (inL (.unpack (m:=m) (n:=m))) (inR g)) ?_
  intro x
  simp only [forSign,Equiv.trans_apply]
  cases (finSumFinEquiv (m:=m+m) (n:=i+i)).symm x <;> rfl

def relabel {e : A ≃ B} (p : Expr K (fun x => e x)) :
    Expr K (Initial.relabel (I:=C) e) :=
  .correct (.dispatch (here _) p.inL (.atom .r)) (by rintro (_|_) <;> rfl)

end Expr
end FastLDMI.Numeric.Entry.Code
