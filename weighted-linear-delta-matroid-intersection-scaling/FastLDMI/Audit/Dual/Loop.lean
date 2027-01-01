import FastLDMI.Audit.Dual.Stage

/-!
# Coverage survives every iteration of the same period

Each separate stage uses a prefix of the same mark account. The endpoint
of the final search is included even when it exits the geometric region.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive LoopRun (l : Limits) (E : Engine t m I K X) (w : Window) :
    Node t m X → Node t m X → Route m → Clock → Prop where
  | stop {x y r a} (step : StageRun l E w x y r a) (done : r ≠ .again) :
      LoopRun l E w x y r (a+Clock.fields 1 1 1)
  | next {x v y r a c} (step : StageRun l E w x v .again a)
      (tail : LoopRun l E w v y r c) :
      LoopRun l E w x y r (a+Clock.fields 1 1 1+c)

theorem LoopRun.run (p : LoopRun l E w x y r a) : E.Loop w x y r a := by
  induction p with
  | stop step done => exact .stop step.run done
  | next step _ ih => exact .next step.run ih

theorem LoopRun.last (p : LoopRun l E w x y r a) : Frame l E y := by
  induction p with
  | stop step => exact step.last
  | next _ _ ih => exact ih

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

/-- The cache height is used only to check the hypotheses of the actual
partial implementation. No operation is assumed on unreachable states. -/
theorem loop {es : List Event} {q : Bill} {base : Node t m X} {h₀ : ℕ}
    (s : E.Dimensions) (budget : DataBound l b)
    (safe : Safe l (E.snap x)) (since : Since l b (E.snap x))
    (act : E.Active A b w base x q) (cap : E.Safe A b w base h₀)
    (on : C.active w.zone x) (below : C.height x ≤ h₀ + 2*q.spent)
    (h : E.Book A b w x y r a es) : LoopRun l E w x y r a := by
  induction h generalizing q with
  | stop cur exec _ _ done =>
    exact .stop (stage ops s on (below.trans (cap act)) budget cur safe since exec) done
  | next cur exec e tail ih =>
    have fit := below.trans (cap act)
    have step := stage ops s on fit budget cur safe since exec
    obtain ⟨v,r,a,j,run,n,p,_,active,hv,_⟩ := ops.stage s cur on fit
    obtain ⟨rfl,rfl,rfl⟩ := exec.unique ops.det run
    have next := act.next n e
    have spread := Dynamic.Rules.expense_le e
    exact .next step (ih step.last.safe (since.trans e.events) next active (by
      rw [Bill.add_spent]; omega))

end FastLDMI.Audit.Dual
