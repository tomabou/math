import FastLDMI.Audit.Field.Agree
import FastLDMI.Audit.Field.Resize

/-! Composition rules for the syntactic check. They suffice even if
the implementation of multiplication does not satisfy a tensor identity. -/
namespace FastLDMI.Audit.FieldCheck
open MM MM.Schur

variable {F A B C : Type} [Field F] [DecidableEq F]
  {D : ℕ → Prop} {m n k L : ℕ}

theorem ready.pair {p : Expr F A B} {q : Expr F A C} (hp : ready D p) (hq : ready D q) :
    ready D (p.pair q) := ⟨rfl,hp.1,hp.2,hq.1,hq.2⟩

theorem ready.pipe {p : Expr F A B} {q : Expr F B C} (hp : ready D p) (hq : ready D q) :
    ready D (p.pipe q) := ⟨rfl,hp.1,hp.2,hq.2⟩

theorem ready.up {p : Expr F A B} (hp : ready D p) : ready D (p.up (C := C)) :=
  ⟨rfl,rfl,True.intro,hp.2⟩

theorem ready.left {p : Expr F A (B × C)} (hp : ready D p) : ready D p.left :=
  ⟨rfl,hp.1,hp.2,True.intro⟩

theorem ready.right {p : Expr F A (B × C)} (hp : ready D p) : ready D p.right :=
  ⟨rfl,hp.1,hp.2,True.intro⟩

theorem ready.multiply {p : Expr F A (Rect F m k)} {q : Expr F A (Rect F k n)}
    (hp : ready D p) (hq : ready D q) (a : 0 < L) (b : m ≤ L) (c : n ≤ L) (d : k ≤ L)
    (l : D L) (u : D m) (v : D n) (w : D k) :
    ready D (p.multiply q a b c d) :=
  ⟨rfl,rfl,(hp.pair hq).2,l,u,v,w⟩

theorem ready.times {p q : Expr F A (Sq F n)} (hp : ready D p) (hq : ready D q)
    (a : 0 < n) (u : D n) : ready D (p.times q a) :=
  hp.multiply hq a le_rfl le_rfl le_rfl u u u u

theorem ready.resize (a : D m) (b : D n) {i j : ℕ} (c : D i) (d : D j) :
    ready D (Expr.resize (F := F) (m := m) (n := n) i j) :=
  ⟨rfl,resize_ok a b c d True.intro⟩

end FastLDMI.Audit.FieldCheck
