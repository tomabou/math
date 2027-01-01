import FastLDMI.Execution.Steps.Variation

/-! The parent and branch structure of the corrected column calculation. -/
open LDMI
namespace FastLDMI.Steps.Same
open Scan Scan.Machine

variable {V K A B C D : Type} [DecidableEq V] [Field K] [DecidableEq K]
  {d : Axis V} {n m r z : ℕ} {x y : A} {f : A → B} {g : A → C}

theorem use {k : B → C} {v : Scan.Machine.Atom V K k} {p : Scan.Machine.Code d K n f}
    (e : Same p x y) : Same (p.use v) x y := Same.seq e (Same.atom _)

theorem binary {k : B × C → D} {v : Scan.Machine.Atom V K k} {p : Scan.Machine.Code d K n f}
    {q : Scan.Machine.Code d K m g} (e : Same p x y) (u : Same q x y) :
    Same (p.binary q v) x y := use (Same.pair e u)

theorem first {p : Code d K n f} {i j : C} (a : Same p x y) :
    Same (p.first C) (x,i) (y,j) := Same.seq (Same.atom _) a

theorem div {i j : A → K} {p : Code d K n i} {q : Code d K m j}
    (a : Same p x y) (b : Same q x y) : Same (p.div q) x y := by
  unfold Code.div
  refine Same.cast ?_
  exact binary a b

variable {e : A → Data V K} {s : A → State V K} {i j : A → V} {a : A → Option V}
  {p : Code d K n e} {q : Code d K m s} {u : Code d K r i} {v : Code d K z j}

theorem entry (g : Same p x y) (h : Same u x y) (k : Same v x y) :
    Same (p.entry u v) x y := binary (binary (use g) h) k

theorem tag (g : Same q x y) (h : Same u x y) :
    Same (q.tag u) x y := binary (use g) h

theorem parent (g : Same q x y) (h : Same u x y) :
    Same (q.parent u) x y := binary (use g) (tag g h)

theorem cell {j' : A → V} {l : A → K} {b t : ℕ} {f : Code d K b j'} {g : Code d K t l}
    (a : Same p x y) (h : Same u x y) (k : Same v x y) (w : Same f x y) (c : Same g x y) :
    Same (p.cell u v f g) x y := binary (entry a h k) (binary c (entry a h w))

variable [Fintype V]

theorem contact {h : Code d K r a} (f : Same p x y) (c : Same q x y) (b : Same h x y)
    (t : Same v x y) (e : a x = a y) : Same (p.contact q h v) x y := by
  unfold Code.contact Code.specify
  refine Same.cast (Same.option b (binary (use f) t) ?_ e)
  exact fun _ => cell f.first t.first (Same.atom _)
    (binary (use c.first) (Same.atom _)) (binary (use c.first) (Same.atom _))

theorem ratio (a : Same p x y) (b : Same q x y) (c : Same u x y)
    (h : (s x).parent (i x) = (s y).parent (i y)) : Same (p.ratio q u) x y :=
  div (contact a b (parent b c) c h) (contact a b (parent b c) (tag b c) h)

theorem trial (a : Same p x y) (b : Same q x y) (c : Same u x y) (w : Same v x y)
    (h : (s x).parent (i x) = (s y).parent (i y)) : Same (p.trialCell q u v) x y := by
  unfold Code.trialCell Code.specify
  refine Same.cast ?_
  exact cell a w c (tag b c) (ratio a b c h)

end FastLDMI.Steps.Same
