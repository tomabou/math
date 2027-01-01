import FastLDMI.Audit.Dual.Search

/-!
# The two possible epoch headers

The reset and optional observation have no hidden movement. When the
observation is present the priced node immediately after the reset is
also recorded.
-/

open Finset LDMI LDMI.Check
namespace FastLDMI.Audit.Dual
open Scaling Numeric Numeric.Dispatch Numeric.Dispatch.Engine Signed

variable {I K X : Type} {t m : ℕ} {l : Limits}
    {E : Engine t m I K X} {x y u v : Node t m X} {a c : Clock}
    {P : Mask m} {d : Fin m → ℕ} {z : Zone} {w : Window} {r : Route m}

inductive OpeningRun (l : Limits) (E : Engine t m I K X) : Arrows t m X where
  | plain {x u p}
      (low : (E.window x).zone.high = false)
      (reset : E.call x .reset u p) (fu : Frame l E ⟨x.tree,u⟩) :
      OpeningRun l E x ⟨x.tree,u⟩ (E.header x p)
  | marked {x u p v q}
      (high : (E.window x).zone.high = true)
      (reset : E.call x .reset u p) (watch : E.call ⟨x.tree,u⟩ .watch v q)
      (fu : Frame l E ⟨x.tree,u⟩) (safe : Safe l (E.snap ⟨x.tree,v⟩)) :
      OpeningRun l E x ⟨x.tree,v⟩ (E.header x p + Clock.call (.watch : Cmd t m) q)

theorem OpeningRun.run (h : OpeningRun l E x y a) : E.Opening x y a := by
  cases h with
  | plain k reset => exact .plain k reset
  | marked k reset watch => exact .marked k reset watch

theorem OpeningRun.safe (h : OpeningRun l E x y a) : Safe l (E.snap y) := by
  cases h with
  | plain _ _ fu => exact fu.safe
  | marked _ _ _ _ safe => exact safe

variable [Fintype I] [DecidableEq I] [Field K]
    {A : Mat (Axes (Fin t) I) K} {b : I → ℤ}

variable {C : Dynamic.Cache t m X} {rate fee : ℕ}
    (ops : E.Access A b C rate fee)

include ops

theorem opening (s : E.Dimensions) (budget : DataBound l b)
    (g : E.Normal x A b) (fresh : C.clear x) (room : C.height x ≤ E.peak)
    (pos : 0 < (E.live x).card) (fx : Frame l E x) (run : E.Opening x y a) :
    OpeningRun l E x y a := by
  obtain ⟨u,j,h,k,e,on,ht,_⟩ := ops.reset g fresh room pos
  let v : Node t m X := ⟨x.tree,u⟩
  have f : E.face v = (E.face x).reset := e
  have live : E.live v = E.live x := by rw [Engine.live,f]; rfl
  have normal : E.Normal v A b := by
    refine ⟨⟨k,?_⟩,g.positive,?_⟩
    · rw [f]; exact g.valid.reset
    · rw [live]; exact g.reduced
  have fv : Frame l E v := by
    apply frame budget normal.toGood
    · rw [snap,f]; exact fx.safe.reset
    · rw [snap,f]; exact fx.marks.copy rfl
  cases high : (E.window x).zone.high with
  | false =>
    obtain ⟨rfl,rfl⟩ := run.unique ops.det (.plain high h)
    exact .plain high h fv
  | true =>
    have enough : 128*E.data.M < (E.live v).card := by
      rw [live]
      exact (s.inside x pos).2.2.resolve_left (by simp [high])
    have ready : ∀ i, ((E.face v).marks i).seen = none := by rw [f]; exact fun _ => rfl
    obtain ⟨raw,p,watch,_,out,_⟩ := ops.watch normal on (ht.trans room) high enough ready
    obtain ⟨rfl,rfl⟩ := run.unique ops.det (.marked high h watch)
    refine .marked high h watch fv ?_
    change Safe l ((E.views.face raw).snap x.tree)
    rw [out]
    exact fv.safe.watch _

end FastLDMI.Audit.Dual
