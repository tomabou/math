import WLMI.ThreadBits.SparseOutput
import WLMI.Uniformity.TwinRapid

/-! # Final materialization after the last dense distance phase -/
noncomputable section
namespace WLMI.ThreadBits.RapidChecks
open WLMI.History WLMI.Rapid WLMI.Model WLMI.MM WLMI.Delay WLMI.Layer WLMI.Gauss
open WLMI.Twin (tree Value Link)
open WLMI.PivotBits.Near (Advance)
open SparseChecks (InFrame)
open Pending (historyFee)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K} {n r h l b a c N k j : ℕ}
    {J : Kit K r n N h k l} {A B : Mat K r n} {F : Shapes}

set_option maxRecDepth 4096
set_option maxHeartbeats 600000

theorem one (L : Laws C) (F : MM.Shapes) (hr : 0 < r) (hn : r ≤ n)
    {z : Dict K r n} (h : Pending.Valid C z a b) :
    C.safe (Pending.updateFee C F r a b)
      (tree (Rapid.oneUnload (K:=K) F hr hn).program)
      ((Pending.store C r n (outer r) (inner r)).repr z) := by
  let w := b+PivotBits.Near.rate C.g a
  have h₁ := h.joint.mono (show b ≤ w by unfold w; omega)
  apply C.seq _ (C.free rfl)
  apply C.seq (C.free rfl)
  threadOut C
  exact Pending.flush L (h₁.mono (by unfold Pending.updateFee Pending.enlarged; dsimp only; unfold w; omega))
    (PivotBits.Near.values h₁)
    ((Product.middle C F hr hn).mono (by unfold Pending.updateFee Pending.enlarged; dsimp only; unfold w; omega))
    ((Product.saveL C F hr hn).mono (by unfold Pending.updateFee Pending.enlarged; dsimp only; unfold w; omega))
    ((Product.flushR C F hr hn).mono (by unfold Pending.updateFee Pending.enlarged; dsimp only; unfold w; omega))

abbrev desk (C : Machine K) (F : Shapes) (hr : 0 < r) (hn : r ≤ n) :=
  domainOf (Twin.Proofs.WLMI.Rapid.unload C.link F hr hn)

theorem emit (L : Laws C) (F : Shapes) (hr : 0 < r) (hn : r ≤ n)
    (x : Desk K r n) (ha : Height.Table C.g A a) (hb : Height.Table C.g B a)
    (hx : InFrame A B x.1 b) :
    C.safe (historyFee C F r a b)
      (tree (Rapid.unload (K:=K) F hr hn).program)
      ((desk C F hr hn).repr x) := by
  apply C.pair _ (C.free rfl)
  apply C.pair _ (C.free rfl)
  apply C.pair
  · apply C.pair _ (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact one L F hr hn (Pending.valid (outer_pos _) (inner_pos _) ha hx.1)
  · apply C.pair _ (C.free rfl)
    apply C.seq (C.free rfl)
    threadOut C
    exact one L F hr hn (Pending.valid (outer_pos _) (inner_pos _) hb hx.2)

def AtExit (A B : Mat K r n) (z : Config K r n) : Prop :=
  PivotBits.Trace A (Matrix.of z.tab.1.1) ∧ PivotBits.Trace B (Matrix.of z.tab.2.1)

theorem emitExit {x : Desk K r n} (hx : InFrame A B x.1 b) : AtExit A B x.cfg :=
  ⟨outputTrace (outer_pos _) (inner_pos _) hx.1,outputTrace (outer_pos _) (inner_pos _) hx.2⟩

end WLMI.ThreadBits.RapidChecks
end
