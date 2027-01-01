import WLMI.ThreadBits.Paint
import WLMI.ThreadBits.Aspect

/-! # Safe passage between the two implementations of the same instance -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace WLMI.ThreadBits
open History Height Height.Flow LV WLMI.Gauss WLMI.Flag WLMI.Skin Model
open Twin (Joint tree)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n r l t a b c u J j k g D m i s d e : ℕ}
    {O : Origin K l r} {P : Policy}

namespace Materialize
open Twin (world)

theorem panels (F : Tiers.Sharp) (hn : 0 < n) (hr : 0 < r)
    (hu : n ≤ u^22) (hw : r ≤ u^22) (ho : Roots C O i)
    (hc : Product.fee C F.rule n (heightAt C O i) ≤ j) :
    PanelsReady C O j (Skin.Local.product F hn hr hu hw) :=
  fun A ha => C.mono (multiply F hn hr hu hw A (ho.wide ha).entries.2) hc

variable {B : MM.Product K n n r t}

theorem message (hb : PanelsReady C O j B) (ho : Roots C O i) (hi : i ≤ j)
    (x : Skin.Message K n r l) (hx : O.wIn x) :
    C.safe j (tree (Split.messageCode (l:=l) B).program) ((Shape.wIn C n r l).repr x) := by
  apply C.pair (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply Runs.use _ _ (view B x.2.1 (hb _ hx.2) (ho.wide hx.2).2 hi)
  exact Runs.plain rfl (by threadOut C; rfl)

theorem expansion (hb : PanelsReady C O j B) (ho : Roots C O i) (hi : i ≤ j)
    (z : Split.Kept K n r l) (hz : O.wKept z) (y : Memo n) :
    C.safe j (tree (Split.expand (l:=l) B).program)
      (.prod ((Shape.kept C n r l).repr z) ((Shape.memo n).repr y)) := by
  iterate 3 apply C.pair _ (C.free rfl)

  apply Runs.use _ _ (view B z.2.1.1 (hb _ hz.2) (ho.wide hz.2).2 hi)
  exact Runs.plain rfl (by threadOut C; rfl)

theorem borrow {window : Flag.Range} (B : ∀ o : Twin.World, MM.Product o.El n n r t)
    (eB : coherent% B) (p : Flag.CallBound n l P window a b c)
    (hb : PanelsReady C O j (B (world K))) (ho : Roots C O i) (hi : i ≤ j)
    (hp : SolvedDense C O j i (p.program (world K))) :
    SolvedWide C O j i ((Split.borrow B eB p).program (world K)) := by
  constructor
  · intro x hx
    have em := Twin.Proofs.WLMI.Skin.Split.messageCode (l:=l) C.link (B (world K))
      (B (world K)) (eB (world K) (world K) C.link)
    exact JTrace.input (Split.messageCode (B (world K))) x em (message hb ho hi x hx)
      (hp.check _ ⟨hx.1,ProgramPath.switch hx.2⟩)
  · intro x v
    change Ranks i (out ((p.program (world K)).input (Split.messageCode (B (world K)))) x v).2.1
    erw [Flow.input]
    exact hp.output _ _

end Materialize
end WLMI.ThreadBits
