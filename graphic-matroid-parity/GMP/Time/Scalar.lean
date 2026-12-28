import GMP.Time.Checked

/-!
# Notation for compound scalar expressions

The constructors below are macros in the mathematical sense. Each
expands to the same primitive bind, branch and arithmetic operations.
A pair expression computes both entries independently. No common
subexpression elimination is implicit.
-/

namespace GMP.Cost

variable {F X Y Z : Type} [Field F] [DecidableEq F]

def ref (p : X → Y) (x : X) : Run Y := ret (p x)

def both (p : X → Run Y) (q : X → Run Z) (x : X) : Run (Y × Z) :=
  bind (p x) (fun a => bind (q x) (fun b => ret (a,b)))

def binary (op : ℕ → ℕ → Run Y) (p q : X → Run ℕ) (x : X) : Run Y :=
  bind (p x) (fun a => bind (q x) (fun b => op a b))

def choice (test : X → Run Bool) (p q : X → Run Y) (x : X) : Run Y :=
  branch (test x) (fun _ => p x) (fun _ => q x)

namespace Expr

theorem ref {p : X → Y} (s : Scalar F Y) (h : View F p) : Expr F (Cost.ref p) :=
  .value s h

theorem both {p : X → Run Y} {q : X → Run Z} (a : Expr F p) (b : Expr F q) :
    Expr F (Cost.both p q) := by
  apply Expr.bind a (q := fun x : X × Y => Cost.bind (q x.1) (fun z => ret (x.2,z)))
  apply Expr.bind (p := fun x : X × Y => q x.1)
    (q := fun t : (X × Y) × Z => ret (t.1.2,t.2))
  · exact .input (.fst .arg) b
  exact .value (.pair a.scalar b.scalar) (.pair (.snd (.fst .arg)) (.snd .arg))

theorem binary {op : ℕ → ℕ → Run Y} {p q : X → Run ℕ}
    (o : IndexOp op) (a : Expr F p) (b : Expr F q) : Expr F (Cost.binary op p q) := by
  apply Expr.bind a (q := fun x : X × ℕ => Cost.bind (q x.1) (fun z => op x.2 z))
  apply Expr.bind (p := fun x : X × ℕ => q x.1)
    (q := fun t : (X × ℕ) × ℕ => op t.1.2 t.2)
  · exact .input (.fst .arg) b
  exact .idx o (.snd (.fst .arg)) (.snd .arg)

theorem choice {test : X → Run Bool} {p q : X → Run Y}
    (t : Expr F test) (a : Expr F p) (b : Expr F q) : Expr F (Cost.choice test p q) :=
  .branch t a b

end Expr

@[simp] theorem both_val (p : X → Run Y) (q : X → Run Z) (x : X) :
    (both p q x).1 = ((p x).1,(q x).1) := rfl

@[simp] theorem both_cost (p : X → Run Y) (q : X → Run Z) (x : X) :
    (both p q x).2 = (p x).2 + ((q x).2 + 0 + 1) + 1 := rfl

@[simp] theorem binary_val (op : ℕ → ℕ → Run Y) (p q : X → Run ℕ) (x : X) :
    (binary op p q x).1 = (op (p x).1 (q x).1).1 := rfl

@[simp] theorem binary_cost (op : ℕ → ℕ → Run Y) (p q : X → Run ℕ) (x : X) :
    (binary op p q x).2 = (p x).2 + ((q x).2 + (op (p x).1 (q x).1).2 + 1) + 1 := rfl

end GMP.Cost
