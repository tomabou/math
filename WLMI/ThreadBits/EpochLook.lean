import WLMI.ThreadBits.EpochPlainDeck
import WLMI.ThreadBits.RibbonRange
import WLMI.ThreadBits.EpochBudget

/-! # Looking up bounded query rows in the interval index -/
noncomputable section
namespace WLMI.ThreadBits.EpochChecks
open WLMI.History WLMI.Height WLMI.Panel WLMI.Epoch WLMI.Model
open WLMI.PivotBits (Joint)
open WLMI.PivotBits.Wide
open WLMI.PivotBits.TraceCheck (plain cat fork)
open WLMI.Twin (tree Value Link world)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
    {n d k b τ l j m r a h b₀ j₀ M χ : ℕ} {J : Bands.Rack K n h}
    {E : Engine J d k l b₀ j₀ M χ τ} {α : Weave.Good K l} {w : Base K n d}

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

theorem Balanced.look (hJ : Balanced J) (L : Laws C) (l lo u : ℕ) (x : V)
    {v : Delay.Vec K (d+k)} (hx : x.snd.snd = (Pending.vec C (d+k)).repr v)
    (hv : ∀ i, C.small b (C.code (v i))) :
    C.safe b (tree (Bands.lookCode J (d:=d) (k:=k) (l:=l) lo u).program) x := by
  apply L.option (C.free rfl) (fun _ => C.free rfl)
  intro y _
  apply L.option _ (fun _ => C.free rfl) (fun _ _ => C.free rfl)
  apply C.seq
  · exact C.free (fork rfl (fork rfl (cat rfl (limits _ _ _ _))))
  apply hJ.forest.range L l _ hv
  threadOut C
  exact hx

end WLMI.ThreadBits.EpochChecks
end
