import FastLDMI.Audit.Dual.Epoch

/-!
# A checked replay of a complete executed digit

The prerequisites are the same as for the legal dispatcher, including
its empty cache, initial comparison and price reset. We also name static
scalar bounds on the digit's initial fields.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive RoundsRun (l : Limits) (E : Engine t m I K X) : Arrows t m X where
  | done (x) (empty : (E.count x).out = 0) (fx : Frame l E x) :
      RoundsRun l E x x (E.checks x)
  | more {x v y a c} (live : 0 < (E.count x).out)
      (step : EpochRun l E x v a) (tail : RoundsRun l E v y c) :
      RoundsRun l E x y (E.checks x+a+c)

inductive DigitRun (l : Limits) (E : Engine t m I K X) : Arrows t m X where
  | go {x v y a c} (fx : Frame l E x)
      (start : E.Align x v a) (fv : Frame l E v)
      (body : RoundsRun l E v y c) :
      DigitRun l E x y (a+c)

theorem RoundsRun.run (p : RoundsRun l E x y a) : E.Rounds x y a := by
  induction p with
  | done x empty => exact .done x empty
  | more live step _ ih => exact .more live step.run ih

theorem RoundsRun.last (p : RoundsRun l E x y a) : Frame l E y := by
  induction p with
  | done _ _ fx => exact fx
  | more _ _ _ ih => exact ih

theorem DigitRun.run (p : DigitRun l E x y a) : E.Digit x y a := by
  cases p with | go _ start _ body => exact .go start body.run

theorem DigitRun.last (p : DigitRun l E x y a) : Frame l E y := by
  cases p with | go _ _ _ body => exact body.last

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem rounds {k : ℕ} (s : E.Dimensions) (budget : DataBound l b)
    (normal : E.Normal x A b) (fresh : C.clear x) (guard : E.Room A b C x)
    (safe : Safe l (E.snap x)) (marks : Band l k (E.snap x))
    (room : k + E.measure x ≤ l.rounds) (run : E.Rounds x y a) :
    RoundsRun l E x y a := by
  induction run generalizing k with
  | done x empty =>
    exact .done _ empty (frame budget normal.toGood safe (marks.mono (by omega)))
  | more live period _ ih =>
    obtain ⟨v,j,p,seg,clear,next,_⟩ := ops.period s normal fresh guard live
    obtain ⟨rfl,rfl⟩ := period.unique ops.det seg.epoch
    have decrease := seg.decreases
    obtain ⟨step,band⟩ := epoch ops s budget normal fresh guard live safe marks (by omega) period
    exact .more live step (ih seg.normal clear next step.last.safe band (by omega))

theorem digit (s : E.Dimensions) (good : E.Good x A b)
    (fresh : C.clear x) (zero : C.height x = 0) (cmp : E.Comparator A b x)
    (n : l.n = E.n) (weights : Box b l.weight) (prices : Box (E.snap x).dual l.dual)
    (length : x.tree.lengthSum ≤ l.length) (initial : E.Reset x)
    (run : E.Digit x y a) : DigitRun l E x y a := by
  have budget : DataBound l b := ⟨by rw [n]; exact s.pairs,weights⟩
  have safe := Safe.start (l:=l) prices length
  have marks : Band l 0 (E.snap x) := by
    intro i
    change |((E.face x).marks i).z - (base (Scaling.quota l.n) : ℤ)| ≤ _
    rw [initial i,n,sub_self,abs_zero]
    omega
  have fx := frame budget good safe (marks.mono (Nat.zero_le _))
  cases run with
  | go start tail =>
    obtain ⟨v,j,al,ok,e,norm,on,le,_⟩ := ops.clear_align good fresh (by omega)
    obtain ⟨rfl,rfl⟩ := al.unique ops.det start
    have same : E.snap v = E.snap x := by
      rw [snap,snap,e]
      exact Face.snap_eq norm.kept.equiv
    have fv := align fx e norm
    have room : 0 + E.measure v ≤ l.rounds := by
      rw [Nat.zero_add,Limits.rounds,n]; exact s.measure v
    exact .go fx al fv (rounds ops s budget ok on (s.initial cmp same (by omega))
      fv.safe (marks.copy (by rw [same])) room tail)

end FastLDMI.Audit.Dual
