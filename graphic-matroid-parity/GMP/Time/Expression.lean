import GMP.Time.Scalar

/-!
# Composition of scalar expressions

These convenience operators expand to charged primitive bind
operations. They introduce no new instruction forms.
-/

namespace GMP.Cost

variable {X Y Z W F : Type} [Field F] [DecidableEq F]

def via (p : X → Run Y) (q : Y → Run Z) (x : X) : Run Z := bind (p x) q
def apply₂ (f : Y × Z → Run W) (p : X → Run Y) (q : X → Run Z) :=
  via (both p q) f

theorem Expr.via {p : X → Run Y} {q : Y → Run Z} (a : Expr F p) (b : Expr F q) :
    Expr F (Cost.via p q) :=
  Expr.bind (q := fun z : X × Y => q z.2) a (.input (.snd .arg) b)

theorem Expr.apply₂ {p : X → Run Y} {q : X → Run Z} {f : Y × Z → Run W}
    (h : Expr F f) (a : Expr F p) (b : Expr F q) : Expr F (Cost.apply₂ f p q) :=
  (a.both b).via h

@[simp] theorem via_val (p : X → Run Y) (q : Y → Run Z) (x : X) :
    (via p q x).1 = (q (p x).1).1 := rfl

@[simp] theorem via_cost (p : X → Run Y) (q : Y → Run Z) (x : X) :
    (via p q x).2 = (p x).2 + (q (p x).1).2 + 1 := rfl

@[simp] theorem apply₂_val (f : Y × Z → Run W) (p : X → Run Y) (q : X → Run Z) (x : X) :
    (apply₂ f p q x).1 = (f ((p x).1,(q x).1)).1 := rfl

@[simp] theorem apply₂_cost (f : Y × Z → Run W) (p : X → Run Y) (q : X → Run Z) (x : X) :
    (apply₂ f p q x).2 = (p x).2 + (q x).2 + (f ((p x).1,(q x).1)).2 + 3 := by
  simp only [apply₂,via_cost,both_val,both_cost]
  omega

def combine (op : F → F → Run F) (p q : X → Run F) :=
  apply₂ (fun z => op z.1 z.2) p q

theorem Expr.combine {p q : X → Run F} {op : F → F → Run F} (o : FieldOp F op)
    (a : Expr F p) (b : Expr F q) : Expr F (Cost.combine op p q) :=
  .apply₂ (.field o (.fst .arg) (.snd .arg)) a b

omit [Field F] [DecidableEq F] in
@[simp] theorem combine_val (op : F → F → Run F) (p q : X → Run F) (x : X) :
    (combine op p q x).1 = (op (p x).1 (q x).1).1 := rfl

omit [Field F] [DecidableEq F] in
@[simp] theorem combine_cost (op : F → F → Run F) (p q : X → Run F) (x : X) :
    (combine op p q x).2 = (p x).2 + (q x).2 + (op (p x).1 (q x).1).2 + 3 :=
  apply₂_cost _ _ _ _

omit [DecidableEq F] in
theorem combine_add_le {p q : X → Run F} {x : X} {a b : ℕ}
    (hp : (p x).2 ≤ a) (hq : (q x).2 ≤ b) :
    (combine fadd p q x).2 ≤ a+b+4 := by
  rw [combine_cost]
  dsimp only [fadd]
  omega

end GMP.Cost

