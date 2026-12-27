import WLMI.Height.Layers
import WLMI.Recursion.LongSolve

/-! # Concrete instances of the recursive layer contracts -/
noncomputable section
namespace WLMI.Height.Origin
open WLMI.Gauss WLMI.Flag WLMI.Flag.Tiers WLMI.Skin WLMI.Model WLMI.LV WLMI.Height.Flow
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [DecidableEq K] {n m l R t a b c u J j k g D N h : ℕ}
    {P : Policy} (O : Origin K l R)

theorem nearPlot (B : MM.Product K n n R u) (T : Glass K n a) (F : Families K n J)
    (hh : sizeOK P n J D g) (hk : k ≤ n)
    (hs : 100000*(n+1)^2 + 100*(P.error+P.margin) + u+a+
      (J+1)*planFee n J D ≤ t) :
    O.wPlot (Split.tools (b:=b) B T F hh hk hs) := by
  intro x hx v
  exact hx

private theorem draws {X Y : Type} {I : X → Prop} {J : Y → Prop}
    {f : X × Vec (Word l) m → Y} (A : Build K f t) (h : ∀ x, I x → ∀ v, J (f (x,v))) :
    Maps (randomize A) I J := by
  intro x hx v
  have he : out (randomize A) x v = f (x,v) := (A.spec (x,v)).1
  rw [he]
  exact h x hx v

theorem farPlot (Q : Copanel.Select K n R t) (U : Skin.Kit K n R u) (G : Three.Gear n N h j)
    (H : Survey.Room n m (R+R) k J l) (hk : k ≤ n) (hg : sizeOK P n (128*J) D g)
    (hl : n+n < 2^l) :
    O.wPlot (Survey.equipment Q U G H hk hg hl) := by
  exact draws (I:=O.wNew) (J:=O.wPending) (Survey.plotCode Q U H D)
    (fun _ hx _ => hx)

theorem selects (F : Sharp) (hr : 0 < R) (n : ℕ) :
    Selects (Skin.Local.nearKit (K:=K) F hr n).lens := by
  unfold Skin.Local.nearKit
  apply kit_selects

def WideLoop (p : Skin.Call K n R l) :=
  ∃ (step : Jet K (Split.Round K n R l) (Split.Ending K n R l))
    (restore : Jet K (Split.Both K n R l × Memo n) (Memo n)) (k : ℕ),
    p = (Jet.nest step restore Split.backupD k).input Split.fromZero ∧
    Maps step O.wRound (Next O.wRound O.wFrames) ∧
    ∀ x, O.wIn x → ∀ w,
      Nest O.wRound O.wFrames step Split.backupD restore k (x,0) w

def DenseLoop (p : Flag.Call K n l) :=
  ∃ (step : Jet K (Flag.Round K n l) (Flag.Ending K n l)) (a : ℕ)
    (A : Build K (fun z : Flag.Both K n × Memo n => Flag.undo z) a) (k : ℕ),
    p = (Jet.many step A Flag.backupD k).input Flag.fromZero ∧
    Maps step O.dRound (Next O.dRound O.dFrames) ∧
    ∀ x, O.dIn x → ∀ w,
      Many O.dRound O.dFrames step A Flag.backupD k (x,0) w

variable {o : Twin.World} (A : Origin o.El l R) {U W B C z e f v d r : ℕ}

theorem wBuild (T : ∀ o : Twin.World, Split.Tools o.El n R l P k J g t b)
    (eT : coherent% T) (hj : n+n ≤ 2^J)
    (p : Split.CutBound n R l P none (min n (k*Ball.quota J)) U d c)
    (z₀ : Split.CallBound n R l P (some g) a z e)
    (q : Split.Adaptive n R l P g u W v f)
    (ht : A.wPlot (T o)) (hp : A.wCut (p.program o)) (hq : A.wCut (q.program o)) :
    A.WideLoop ((Split.combine T eT hj p z₀ q).program o) := by
  let step := (Split.openStage (T o) (p.program o)).link
    ((T o).plot.link (Split.finish (T o) (z₀.program o) (q.program o)))
  exact ⟨step,Split.restore (T o),rounds n J k,rfl,A.wStage ht hp (z₀.program o) hq,
    fun x hx w => (A.wCombine T eT hj p z₀ q ht hp hq x hx w).1⟩

theorem dBuild (T : ∀ o : Twin.World, Glass o.El n t) (eT : coherent% T)
    (hj : n+n ≤ 2^J) (p : Flag.Opening n l P k a b c)
    (q : Flag.Closing n l P k J U u v r B C)
    (hp : A.dOpen (p.program o)) (hq : A.dClose (q.program o)) :
    A.DenseLoop ((Flag.combine T eT hj p q).program o) := by
  let step := (p.program o).carry.link (q.program o)
  exact ⟨step,_,Flag.undoCode (T o),rounds n J k,rfl,Maps.link hp hq,
    fun x hx w => (A.dCombine T eT hj p q hp hq x hx w).1⟩

end WLMI.Height.Origin
end
