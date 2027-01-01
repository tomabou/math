import FastLDMI.Numeric.Code.Arrays

/-!
# Programs for the four selection rules and the larger color class

Candidates and color counts are computed before the final filter. The
score of an individual vertex is evaluated at that vertex only. All loops
are over the fixed capacities, including inactive slots.
-/

namespace FastLDMI.Numeric.Machine.Prog

open Finset

variable {A : Type} {t m : ℕ} {B : A → HeapTree t m}
    {U : A → Mask t} {v : A → Fin m} {r : A → Rule} {h : A → ℕ}
    {size : A → Fin m → ℕ} {P : A → Mask m} {w : A × Fin m → ℕ}

def small (p : Prog B) : Prog (fun x => (B x).small) :=
  filter p.verts (le (p.lift.degree right) (low 2))

def equal (p : Prog B) (u : Prog U) : Prog (fun x => (B x).equal (U x)) :=
  filter p.small (eq .nat (p.lift.number u.lift right) (p.lift.degree right))

def rich (p : Prog B) (u : Prog U) : Prog (fun x => (B x).rich (U x)) :=
  filter p.small (lt (p.lift.degree right) (p.lift.number u.lift right))

def excess (p : Prog B) (u : Prog U) (i : Prog v) :
    Prog (fun x => (B x).excess (U x) (v x)) :=
  minus (p.number u i) (p.degree i)

def rule (p : Prog B) (u : Prog U) : Prog (fun x => (B x).rule (U x)) :=
  branch (eq .nat p.verts.card (low 1)) (tag .single)
    (branch (le (times (low 4) p.verts.card) u.card) (tag .dense)
      (branch (le p.verts.card (times (low 4) (p.equal u).card))
        (tag .individual) (tag .sparse)))

def candidates (p : Prog B) (u : Prog U) (k : Prog h) (z : Prog size) (q : Prog r) :
    Prog (fun x => (B x).candidates (U x) (h x) (size x) (r x)) := by
  let dense := filter p.verts (lt (p.lift.degree right) (p.lift.number u.lift right))
  let narrow := filter (p.equal u) (le (z.lift.read right) k.lift)
  let program := branch (eq .rule q (tag .single)) p.verts
    (branch (eq .rule q (tag .dense)) dense
      (branch (eq .rule q (tag .individual)) narrow (p.rich u)))
  refine program.cast ?_
  intro x
  cases e : r x <;> simp [Tree.candidates]

def score (p : Prog B) (u : Prog U) (q : Prog r) (i : Prog v) :
    Prog (fun x => (B x).score (U x) (r x) (v x)) :=
  branch (eq .rule q (tag .dense)) (p.excess u i) (low 1)

def sideScore (p : Prog B) (a : Prog P) (s : Prog w) (color : Bool) :
    Prog (fun x => (B x).sideScore (P x) (fun i => w (x,i)) color) :=
  let sideMask := filter a (eq .bool (p.shade.lift.read right) (flag color))
  sideMask.bind (sumOn right ((pair left.fst right).seq s))

def majority (p : Prog B) (a : Prog P) (s : Prog w) :
    Prog (fun x => (B x).majority (P x) (fun i => w (x,i))) :=
  le (p.sideScore a s false) (p.sideScore a s true)

def choose (p : Prog B) (a : Prog P) (s : Prog w) :
    Prog (fun x => (B x).choose (P x) (fun i => w (x,i))) :=
  (p.majority a s).bind (filter a.lift (eq .bool (p.shade.lift.lift.read right) left.snd))

def selected (p : Prog B) (u : Prog U) (k : Prog h) (z : Prog size) :
    Prog (fun x => (B x).selected (U x) (h x) (size x)) :=
  (p.rule u).bind
    (pair right (choose p.lift (candidates p.lift u.lift k.lift z.lift right)
      (score p.lift.lift u.lift.lift left.snd right)))

abbrev SelectInput (t m : ℕ) := HeapTree t m × Mask t × ℕ × (Fin m → ℕ)

def selection (t m : ℕ) :=
  selected (left (A:=HeapTree t m) (B:=Mask t × ℕ × (Fin m → ℕ)))
    right.fst right.snd.fst right.snd.snd

end FastLDMI.Numeric.Machine.Prog
