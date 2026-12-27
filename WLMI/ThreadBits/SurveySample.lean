import WLMI.ThreadBits.FitCompiler
import WLMI.ColorHeight.Lut
import WLMI.ThreadBits.Choices

/-! # Sample restriction and extension and the forecast step -/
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


theorem restored (hm : 0 < m) :
    plain (tree (Survey.restoreCode (K:=K) (n:=n) hm).program) := by
  have h : plain (tree (Survey.spreadCode (K:=K) (n:=n) hm).program) :=
    cat rfl (Orders.book hm)
  exact fork (cat (fork rfl (fork rfl h)) rfl) rfl

theorem trial (R : Survey.Room n m r k J l) (hb : k ≤ b) (hd : b ≤ n)
    (L : Laws C) (S : FitLaws C) (hj : J ≤ i) (hn : n ≤ i) (hf : Fitting.fee i ≤ j)
    (x : History.V) :
    C.safe j (tree (Survey.trial (K:=K) R hb hd).code.program) x := by
  have hp := R.pos
  have hm := R.fits
  have he := R.bits
  by_cases h : m = n
  · subst m
    unfold Survey.trial
    dsimp only
    rw [dite_eq_left (rfl : n = n)]
    apply C.seq (C.free rfl)
    exact Fitting.fitters L S hj hf hp (by omega : b ≤ 2*n) he R.levels hn _
  · unfold Survey.trial
    dsimp only
    rw [dite_eq_right h]
    apply C.seq _ (C.free (restored hp))
    apply C.seq (C.free rfl)
    apply C.pair (C.free rfl)
    exact C.seq (C.free rfl) (Fitting.fitters L S hj hf hp
      ((min_le_left ..).trans (by omega) : Survey.allowance n m b ≤ 2*m)
      (by omega) R.levels (by omega) _)

theorem step (L : Laws C) (hd : D ≤ j)
    {f : Survey.Sample n m → Fit n} {go : Survey.Check n m → Target n}
    (A : Build K f (Survey.sampleTime n m J)) (B : Build K go t)
    (ha : ∀ x, C.safe j (tree A.program) x) (hb : ∀ x, C.safe j (tree B.program) x) (x : History.V) :
    C.safe j (tree (Survey.stepCode D A B).program) x := by
  apply C.branch
  · exact C.seq (C.pair (L.lower _ D hd (C.free rfl)) (C.free rfl)) (C.free rfl)
  · exact C.free rfl
  · apply C.seq (C.pair (C.free rfl) (C.seq (C.free rfl) (ha _)))
    apply C.branch
    · exact C.seq (C.pair (C.free rfl) (L.lower _ D hd (C.free rfl))) (C.free rfl)
    · exact C.pair (C.free rfl) (C.pair (C.free rfl) (L.lower _ D hd (C.free rfl)))
    · exact C.seq (C.pair (C.pair (C.seq (C.free rfl) (Plan.next L hd _))
        (C.free rfl)) (C.free rfl)) (hb _)

end WLMI.ThreadBits.Scanning
