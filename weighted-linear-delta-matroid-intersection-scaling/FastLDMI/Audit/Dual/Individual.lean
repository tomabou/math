import FastLDMI.Audit.Dual.Common

/-!
# Simultaneous individual increments

The maximum exchange following the raise can consume every terminal.
Its output price bound uses only the already checked raised state.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive IndividualRun (l : Limits) (E : Engine t m I K X) (P : Mask m) :
    Arrows t m X where
  | go {x u v y d a b p raw c}
      (ask : E.Ask P true none x u d a) (up : E.Up P true d u v b)
      (mx : E.call v .maximum raw p) (al : E.Align ⟨v.tree,raw⟩ y c)
      (checked : Shift l E u d v) (middle : Frame l E ⟨v.tree,raw⟩)
      (out : Frame l E y) :
      IndividualRun l E P x y (a+b+Clock.call (.maximum : Cmd t m) p+c)

theorem IndividualRun.run (h : IndividualRun l E P x y a) :
    E.Individual P x y a := by
  cases h with | go t u v g => exact .go t u v g

theorem IndividualRun.last (h : IndividualRun l E P x y a) : Frame l E y := by
  cases h; assumption

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem individual (budget : DataBound l b) (g : E.Good x A b)
    (fresh : C.clear x) (room : C.height x ≤ E.peak) (picked : C.picked x P)
    (fx : Frame l E x) (q : Query E.data x.tree (E.face x) P true none)
    (run : E.Individual P x y a) : IndividualRun l E P x y a := by
  obtain ⟨u,k,test,ok,eq,wd,picked',f₀,h₀,_⟩ := ops.individual g fresh room q picked
  have gu : E.Good ⟨x.tree,u⟩ A b := by
    refine ⟨ok,?_⟩
    change Valid A b x.tree (E.views.face u)
    rw [eq]; exact g.valid
  have fu : Frame l E ⟨x.tree,u⟩ := by
    apply frame budget gu
    · change Safe l ((E.views.face u).snap x.tree)
      rw [eq]; exact fx.safe
    · change Band l l.rounds ((E.views.face u).snap x.tree)
      rw [eq]; exact fx.marks
  have qu : Query E.data x.tree (E.views.face u) P true none := by
    rw [eq]; exact q
  have wu : x.tree.Width (E.views.face u).chart P true
      (x.tree.limit none (List.finRange m)) (E.views.answer u) := by
    rw [eq]; exact wd
  obtain ⟨v,h,up,k',eq',f₁,h₁,_⟩ := ops.advance gu f₀ (h₀.trans room) qu picked' wu
  obtain ⟨gv,bound⟩ := shift budget fu gu qu wu k' eq'
  obtain ⟨w,p,mx,kw,out,f₂,h₂,_⟩ := ops.maximum gv f₁ (h₁.trans (h₀.trans room))
  have safe := bound.after.safe.maximum out
  obtain ⟨M,t',f,step,_,ff⟩ := out
  have gw : E.Good ⟨x.tree.shorten (E.views.answer u),w⟩ A b := by
    refine ⟨kw,?_⟩
    change Valid A b _ (E.views.face w)
    rw [ff]
    exact gv.valid.pivot step
  have fw := frame budget gw safe (bound.after.marks.copy (show
      ((E.views.face w).snap _).z = _ by rw [ff]; rfl))
  obtain ⟨y',j,al,_,yy,norm,_⟩ := ops.clear_align gw f₂ (h₂.trans (h₁.trans (h₀.trans room)))
  obtain ⟨rfl,rfl⟩ := run.unique ops.det (.go (.go test) (.go up) mx al)
  exact .go (.go test) (.go up) mx al bound fw (align fw yy norm)

end FastLDMI.Audit.Dual
