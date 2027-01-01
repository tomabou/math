import FastLDMI.Audit.Dual.Raise
import FastLDMI.Global.Legal.Digit

/-!
# Control of the integer values of a physical request

A Frame is an annotation on a real dispatcher node. A Shift additionally
checks the table consumed by the raise command and records the exact
coordinate addition on its output.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

structure Frame (l : Limits) (E : Engine t m I K X) (x : Node t m X) : Prop where
  safe : Safe l (E.snap x)
  marks : Band l l.rounds (E.snap x)
  fees : Box (E.face x).chart.fee l.unit

structure Shift (l : Limits) (E : Engine t m I K X)
    (x : Node t m X) (d : Fin m → ℕ) (y : Node t m X) : Prop where
  before : Frame l E x
  after : Frame l E y
  width : WidthBound l d
  delta : Box (results x d).out.2 l.step
  equation : ∀ i, (E.snap y).dual i =
    (E.snap x).dual i + (results x d).out.2 i

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

theorem frame (budget : DataBound l b) (good : E.Good x A b)
    (safe : Safe l (E.snap x)) (marks : Band l l.rounds (E.snap x)) :
    Frame l E x :=
  ⟨safe,marks,marks.fee budget good.valid⟩

omit [DecidableEq I] [Field K] in
theorem Frame.fee_sum (h : Frame l E x) (budget : DataBound l b) (d : Finset I) :
    |total (E.face x).chart.fee d| ≤ l.mass :=
  subtotal h.fees budget.width _

omit [Fintype I] [DecidableEq I] [Field K] in
theorem align (p : Frame l E x) (f : E.face y = E.face x)
    (h : x.tree.Normalized y.tree (E.live x) (List.finRange m)) : Frame l E y := by
  have eq : E.snap y = E.snap x := by
    rw [snap,snap,f]
    exact Face.snap_eq h.kept.equiv
  constructor
  · rw [eq]; exact p.safe
  · rw [eq]; exact p.marks
  · rw [f]; exact p.fees

theorem shift {ind : Bool} {c : Option ℕ} {raw : X}
    (budget : DataBound l b) (p : Frame l E x) (g : E.Good x A b)
    (q : Query E.data x.tree (E.face x) P ind c)
    (wd : x.tree.Width (E.face x).chart P ind (x.tree.limit c (List.finRange m)) d)
    (ok : E.views.ok (x.tree.shorten d) raw)
    (e : E.views.face raw = (E.face x).raise (x.tree.prices d)) :
    E.Good ⟨x.tree.shorten d,raw⟩ A b ∧ Shift l E x d ⟨x.tree.shorten d,raw⟩ := by
  obtain ⟨_,_,_,sel,_⟩ := q.chosen
  have good : E.Good ⟨x.tree.shorten d,raw⟩ A b := by
    refine ⟨ok,?_⟩
    change Valid A b _ (E.views.face raw)
    rw [e]
    exact g.valid.raise List.mem_finRange sel.independent wd
  obtain ⟨out,wd',delta⟩ := raised budget p.safe p.marks g.valid q List.mem_finRange wd
  refine ⟨good,p,frame budget good ?_ ?_,wd',delta,?_⟩
  · change Safe l ((E.views.face raw).snap (x.tree.shorten d))
    rw [e]
    exact out
  · apply p.marks.copy
    change ((E.views.face raw).snap (x.tree.shorten d)).z = _
    rw [e]
    rfl
  · intro i
    change (E.views.face raw).chart.price i = _
    rw [e]
    rfl

end FastLDMI.Audit.Dual
