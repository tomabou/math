import GMP.Flat.Program
import GMP.Reduction.Array

/-! # Executing commands with a retained tuple -/

namespace GMP.Flat

open GMP.Cost GMP.Reduction.ArrayCode GMP.Execution.ScalarTrace

section

variable {F X Y Z E S : Type} [Field F] [DecidableEq F]
def bindExpr {p : X → Run Y} {q : X → Y → Run Z}
    (h : Formula F p) (k : Formula F (fun w : X × Y => q w.1 w.2)) :
    Formula F (fun x => Cost.bind (p x) (q x)) :=
  Formula.bind h k

def bindPlan {p : X → Run Y} {q : X → Y → Run Z}
    (h : Formula F p) (k : Plan F (fun w : X × Y => q w.1 w.2)) :
    Plan F (fun x => Cost.bind (p x) (q x)) :=
  Plan.bind h k

def saveBind {p : X → Run Y} {q : X → Y → Run Z} {e : X → E}
    (h : Formula F p) (k : Plan F (fun w : X × Y => keep (e w.1) (q w.1 w.2))) :
    Plan F (fun x => keep (e x) (Cost.bind (p x) (q x))) :=
  Plan.bind h k

def saveJoin {p : X → Run Y} {q : X → Y → Run Z}
    (h : Plan F (fun x => keep x (p x)))
    (k : Plan F (fun w : X × Y => keep w.1 (q w.1 w.2))) :
    Plan F (fun x => keep x (Cost.bind (p x) (q x))) :=
  Plan.pipe h k

def saveEdit {e : X → E} {t : X → Array ℕ} {i v : X → ℕ}
    (a : Wire F (fun x => (e x,t x))) (j : Borrow F i) (w : Borrow F v) :
    Plan F (fun x => keep (e x) (Cost.write (t x) (i x) (v x))) :=
  Plan.update .index a j w

def rotateLast : Wire F (fun z : (X × Y) × Z => ((z.1.1,z.2),z.1.2)) :=
  .comp .assoc (.comp (.split .arg .swap) .unassoc)

def rotateFirst : Wire F (fun z : X × Y × Z => (z.2.1,z.1,z.2.2)) :=
  .comp .unassoc (.comp (.split .swap .arg) .assoc)

def planLoop {n : E → ℕ} {body : ℕ → E → S → Run S}
    (v : Borrow F n)
    (h : Plan F (fun z : ℕ × E × S => keep z.2.1 (body z.1 z.2.1 z.2.2))) :
    Plan F (fun z : E × S => keep z.1 (loop (n z.1) (fun i => body i z.1) z.2)) := by
  have run := Plan.loop (n := fun z : E × S => n z.1) (.comp (.fst .arg) v) h
  have eq : (fun z : E × S =>
      loop (n z.1) (fun i w => keep w.1 (body i w.1 w.2)) z) =
      fun z : E × S => keep z.1 (loop (n z.1) (fun i => body i z.1) z.2) :=
    funext fun z => carry_loop body (n z.1) z.1 z.2
  rw [← eq]
  exact run

/-- Unpack the bound supplied by a preceding scalar expression. -/
def planDynamic {body : E → ℕ → S → Run S}
    (h : Plan F (fun z : ℕ × (E × ℕ) × S =>
      keep z.2.1 (body z.2.1.1 z.1 z.2.2))) :
    Plan F (fun z : (E × S) × ℕ => keep z.1.1 (loop z.2 (body z.1.1) z.1.2)) := by
  have sweep := planLoop (n := fun p : E × ℕ => p.2)
    (body := fun i (e : E × ℕ) => body e.1 i) (.snd .arg) h
  have out := Plan.output sweep (.split .fst .arg)
  exact Plan.input (rotateLast (X := E) (Y := S) (Z := ℕ)) out

end

section

variable {E F X : Type} [Field F] [DecidableEq F]
/-- Save only the second index and value across the first cell edit. -/
def writeBoth {e : X → E} {a b : X → Array ℕ} {i j u v : X → ℕ}
    (m : Wire F (fun x => (e x,a x,b x)))
    (hi : Borrow F i) (hu : Borrow F u) (hj : Borrow F j) (hv : Borrow F v) :
    Plan F (fun x => keep (e x)
      (Cost.bind (Cost.write (a x) (i x) (u x)) fun a' =>
       Cost.bind (Cost.write (b x) (j x) (v x)) fun b' => ret (a',b'))) := by
  have before : Wire F (fun x => ((e x,b x),a x)) :=
    .comp m (.comp (.split .arg .swap) .unassoc)
  have first : Wire F (fun x => (((e x,b x),j x,v x),a x)) :=
    .comp (.save (.pair .index .index) (.pair hj hv))
      (.comp (.split before .arg) rotateLast)
  have one := Plan.update .index first hi hu
  have second : Wire F (fun w : ((E × Array ℕ) × ℕ × ℕ) × Array ℕ =>
      ((w.1.1.1,w.2),w.1.1.2)) :=
    .comp (.split .fst .arg) rotateLast
  have two := Plan.update .index second (.fst (.snd (.fst .arg))) (.snd (.snd (.fst .arg)))
  exact Plan.pipe one (Plan.pipe two (.value .assoc))

end

end GMP.Flat
