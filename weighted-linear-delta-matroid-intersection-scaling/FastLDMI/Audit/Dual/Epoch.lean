import FastLDMI.Audit.Dual.Opening
import FastLDMI.Audit.Dual.Loop
import FastLDMI.Audit.Dual.Finish

/-!
# One actual observation epoch

The proof reuses the original clocks of the command executions. The
mark bound at the right endpoint consumes exactly one unit of quota.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive EpochRun (l : Limits) (E : Engine t m I K X) : Arrows t m X where
  | go {x u v y r a c d}
      (initial : Frame l E x)
      (enter : OpeningRun l E x u a) (fu : Frame l E u)
      (steps : LoopRun l E (E.window x) u v r c)
      (exit : FinishRun l E r v y d) :
      EpochRun l E x y (a+c+d)

theorem EpochRun.run (h : EpochRun l E x y a) : E.Epoch x y a := by
  cases h with | go _ enter _ steps exit => exact .go enter.run steps.run exit.run

theorem EpochRun.last (h : EpochRun l E x y a) : Frame l E y := by
  cases h with | go _ _ _ _ exit => exact exit.last

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem epoch {k : ℕ} (s : E.Dimensions) (budget : DataBound l b)
    (normal : E.Normal x A b) (fresh : C.clear x) (guard : E.Room A b C x)
    (pos : 0 < (E.live x).card) (safe : Safe l (E.snap x)) (marks : Band l k (E.snap x))
    (room : k+1 ≤ l.rounds) (h : E.Epoch x y a) :
    EpochRun l E x y a ∧ Band l (k+1) (E.snap y) := by
  obtain ⟨base,u,j,q,enter,silent,_,_,act,_,_,on,ht,_⟩ :=
    ops.opening s normal pos fresh (guard.current normal.toGood)
  have cap : E.Safe A b (E.window x) base (C.height x) := guard.within silent pos _
  have below := ht.trans (Nat.le_add_right _ (2*q.spent))
  obtain ⟨v,r,c,es,book,picks,active,le,_⟩ := ops.loop s act cap on below
  obtain ⟨v',d,last,_,exit,_⟩ := ops.finish book active le picks
  obtain ⟨rfl,rfl⟩ := h.unique ops.det (.go enter book.loop last)
  have fx := frame budget normal.toGood safe (marks.mono (by omega : k ≤ l.rounds))
  have initial := opening ops s budget normal fresh (guard.current normal.toGood) pos fx enter
  have seed := marks.copy silent.marks
  have since : Since l b (E.snap u) := fun tail =>
    (seed.after act.fresh (act.part.trans tail)).mono room
  have fu := frame budget act.current.normal.toGood initial.safe since.current
  have walk := loop ops s budget initial.safe since act cap on below book
  have out := finish ops budget book walk.last picks active le last
  have band := seed.after act.fresh (act.part.trans book.events)
  exact ⟨.go fx initial fu walk out,band.copy exit.neutral.marks⟩

end FastLDMI.Audit.Dual
