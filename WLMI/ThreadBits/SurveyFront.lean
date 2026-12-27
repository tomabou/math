import WLMI.ThreadBits.SurveyPlan
import WLMI.ThreadBits.SurveyFlags
import WLMI.ThreadBits.OptionalJet

/-! # Initial correction and precision choice in a wide recursive level -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open History Height LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (tree Joint Value)
open PivotBits.TraceCheck (plain cat fork)
variable {K X : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n r l t a b c u J j k g D m i s d e h N L : ℕ}
  {O : Origin K l r} {x y : History.V}

variable {F : MM.Family a a a (a+a+d)} {Q : Copanel.Select K n r t} {T : Kit K n r u}
    {B : Survey.Room n m (r+r) k J l}

theorem initial (L : Laws C) (S : FitLaws C) (H : Roots C O i)
    (ht : Wide.Returning C F T) (hq : Select C F Q) (hk : k ≤ n)
    (hj : J ≤ i) (hn : n ≤ i) (hf : Fitting.fee i ≤ j)
    (hr : redPrice C F r (heightAt C O i) ≤ j) (x : Split.Round K n r l) (hx : O.wRound x) :
    JTrace C j (randomize (Survey.initialCode Q T B hk)) ((Shape.wRound C n r l).repr x) := by
  have h := H.wide hx.2
  obtain ⟨ha,hb⟩ := Wide.sides h
  apply JTrace.randomize
  intro v
  apply C.seq
  · apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact C.mono (polish ht hq _ ha hb ((Shape.price n).repr x.2)) hr
  · exact C.pair (C.free rfl) (C.seq (C.free rfl) (trial B le_rfl hk L S hj hn hf _))

theorem plot (L : Laws C) (S : FitLaws C) (H : Roots C O i)
    (ht : Wide.Returning C F T) (hq : Select C F Q) (hd : D ≤ j)
    (hj : J ≤ i) (hn : n ≤ i) (hf : Fitting.fee i ≤ j)
    (hr : redPrice C F r (heightAt C O i) ≤ j) (x : Split.New K n r l) (hx : O.wNew x) :
    JTrace C j (randomize (Survey.plotCode Q T B D)) ((Shape.wNew C n r l).repr x) := by
  have h := H.wide hx.2
  obtain ⟨ha,hb⟩ := Wide.sides h
  apply JTrace.randomize
  intro v
  apply C.seq
  · apply C.seq _ (C.free rfl)
    apply C.pair _ (C.free rfl)
    apply C.seq (C.free rfl)
    apply C.seq _ (C.free rfl)
    apply C.pair (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact C.mono (polish ht hq _ ha hb ((Shape.price n).repr x.2.2.2.1)) hr
  · exact C.pair (C.free rfl) (C.seq (C.free rfl) (compiled B L S hj hn hf hd _ _ _ _))

end WLMI.ThreadBits.Scanning
