import Rank2.OnlineLocal.StockChange
import Rank2.Auto.Emit

/-! Paid renewal. The slow branch needs exactly two complete
potential scans. The accumulated ticket threshold is obtained by
doubling from 1 to the displayed width. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Stock
open Online Local Local.History Large UniformForest
variable {m k N c : ℕ}

def pay (k N : ℕ) := 2*price (N+1)+price (width k)+2304

def threshold (k : ℕ) : Run ℕ :=
  chain (Layers.binary (width k)) fun n =>
    .step ((capacity k+capacity k)*(8*(5+n))) 32

theorem threshold_eq (k : ℕ) : (threshold k).val = ticket k := by
  simp only [threshold,chain,Run.step,(Layers.binary_ok _).1]
  rfl

theorem threshold_fee (k : ℕ) : Charge (threshold k) (price (width k)+48) := by
  unfold threshold
  exact Charge.chain (b:=32) (Layers.binary_ok _).2 (Charge.step _ _)

def due (W : Wire) (s : Stock m k N) (t : Slip m) :
    EC (Meter.due (W:=W) s.spec t.spec) 128 (price (N+1)+29) := by
  let r := (s.item t.key).val.visits
  let e : EC (Internal.Frag.both
      (.le (.plus (.number r) (.number 1)) (.number k))
      (.le (.number k) (.plus (.number r) (.number 1))) : Code W Flag) 128 0 := by
    emit_ec
  exact (EC.charge _ (s.item_cost t.key) e).pad (by omega)

def enough (W : Wire) (s : Stock m k N) (t : Slip m) (u : Archive (width k) 2) :
    EC (Meter.enough (W:=W) s.spec t.spec u.model) (pay k N) 0 := by
  have hc : 2048 ≤ pay k N := by unfold pay;omega
  let r := (Layers.eval W (s.old t).val.mem.saved).minus (Layers.eval W u.saved)
  let a := EC.charge _ (s.old_cost t) (r.mono hc le_rfl)
  let y := EC.charge _ (threshold_fee k)
    (EC.number (A:=W) (c:=pay k N) (threshold k).val (by omega))
  exact (y.le a (by unfold pay;omega)).relabel (by rw [threshold_eq];rfl)

def renew (W : Wire) (s : Stock m k N) (t : Slip m) (u : Archive (width k) 2) :
    EF (Meter.renew (W:=W) s.spec t.spec u.model) (pay k N) 0 := by
  have hc : 128 ≤ pay k N := by unfold pay;omega
  unfold Meter.renew
  refine EF'.test ((due W s t).mono hc le_rfl)
    (fun _ => EF.ret _) (d:=0) (fun _ => ?_) (by unfold pay;omega)
  exact EF'.test (enough W s t u) (fun _ => EF.ret _) (fun _ => EF.ret _) (by omega)

end Rank2.OnlineLocal.Stock
