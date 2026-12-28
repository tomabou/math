import GMP.Time.Checked

/-!
# Structural rules for checked array programs

These lemmas only rearrange the tuple accepted by the existing checker.
In particular a persistent read-only part is passed through the iteration
and proved equal to the original reference by induction on the loop.
-/

namespace GMP.Reduction.ArrayCode

open GMP.Cost

variable {F X Y Z E S : Type} [Field F] [DecidableEq F]

def keep (x : X) (z : Run Y) : Run (X × Y) := ((x,z.1),z.2)

theorem letExpr {p : X → Run Y} {q : X → Y → Run Z}
    (h : Expr F p) (k : Expr F (fun w : X × Y => q w.1 w.2)) :
    Expr F (fun x => Cost.bind (p x) (q x)) :=
  Expr.bind h k

theorem letChecked {p : X → Run Y} {q : X → Y → Run Z}
    (h : Expr F p) (k : Checked F (fun w : X × Y => q w.1 w.2)) :
    Checked F (fun x => Cost.bind (p x) (q x)) :=
  Checked.bind h k

theorem letKeep {p : X → Run Y} {q : X → Y → Run Z} {e : X → E}
    (h : Expr F p) (k : Checked F (fun w : X × Y => keep (e w.1) (q w.1 w.2))) :
    Checked F (fun x => keep (e x) (Cost.bind (p x) (q x))) :=
  Checked.bind h k

theorem joinKeep {p : X → Run Y} {q : X → Y → Run Z}
    (h : Checked F (fun x => keep x (p x)))
    (k : Checked F (fun w : X × Y => keep w.1 (q w.1 w.2))) :
    Checked F (fun x => keep x (Cost.bind (p x) (q x))) :=
  Checked.pipe h k

theorem editKeep {e : X → E} {t : X → Array ℕ} {i v : X → ℕ}
    (a : Move F (fun x => (e x,t x))) (j : View F i) (w : View F v) :
    Checked F (fun x => keep (e x) (Cost.write (t x) (i x) (v x))) :=
  Checked.update .index a j w

omit [Field F] [DecidableEq F] in
theorem swapLast : Move F (fun z : (X × Y) × Z => ((z.1.1,z.2),z.1.2)) :=
  .comp .assoc (.comp (.split .arg .swap) .unassoc)

omit [Field F] [DecidableEq F] in
theorem swapFirst : Move F (fun z : X × Y × Z => (z.2.1,z.1,z.2.2)) :=
  .comp .unassoc (.comp (.split .swap .arg) .assoc)

theorem carry_loop (body : ℕ → E → S → Run S) (n : ℕ) (e : E) (s : S) :
    loop n (fun i (z : E × S) => keep z.1 (body i z.1 z.2)) (e,s) =
      keep e (loop n (fun i => body i e) s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [loop_succ,loop_succ,ih]; rfl

theorem checkedLoop {n : E → ℕ} {body : ℕ → E → S → Run S}
    (v : View F n)
    (h : Checked F (fun z : ℕ × E × S => keep z.2.1 (body z.1 z.2.1 z.2.2))) :
    Checked F (fun z : E × S => keep z.1 (loop (n z.1) (fun i => body i z.1) z.2)) := by
  have run := Checked.loop (n := fun z : E × S => n z.1) (.comp (.fst .arg) v) h
  have eq : (fun z : E × S =>
      loop (n z.1) (fun i w => keep w.1 (body i w.1 w.2)) z) =
      fun z : E × S => keep z.1 (loop (n z.1) (fun i => body i z.1) z.2) :=
    funext fun z => carry_loop body (n z.1) z.1 z.2
  rw [← eq]
  exact run

/-- Unpack the bound supplied by a preceding scalar expression. -/
theorem checkedDynamic {body : E → ℕ → S → Run S}
    (h : Checked F (fun z : ℕ × (E × ℕ) × S =>
      keep z.2.1 (body z.2.1.1 z.1 z.2.2))) :
    Checked F (fun z : (E × S) × ℕ => keep z.1.1 (loop z.2 (body z.1.1) z.1.2)) := by
  have sweep := checkedLoop (n := fun p : E × ℕ => p.2)
    (body := fun i (e : E × ℕ) => body e.1 i) (.snd .arg) h
  have out := Checked.output sweep (.split .fst .arg)
  exact Checked.input (swapLast (X := E) (Y := S) (Z := ℕ)) out

end GMP.Reduction.ArrayCode
