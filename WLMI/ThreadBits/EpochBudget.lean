import WLMI.ThreadBits.EpochDispatch
import WLMI.ThreadBits.TileDevice

/-! # All local size hypotheses for a menu -/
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

structure MenuReady (C : Machine K) (α : Weave.Good K l) (W : Menu.Supply n d k h l χ)
    (a j : ℕ) : Prop where
  width : 2*k ≤ 2^j
  fee : Panels.fee C.g k (cost C.g n d k a d) ≤ j
  query : Panels.queryFee C d k (cost C.g n d k a d) ≤ j
  stock : Mixed.Stock C α (TileChecks.price C d k (cost C.g n d k a d)) j W.stock

end WLMI.ThreadBits.EpochChecks
end
