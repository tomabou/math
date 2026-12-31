import Rank2.OnlineLocal.StockChange

/-! Apply the chosen update and append its successor history entry.
A replacement uses the old base address even if the tick reaches k. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Stock
open Online Local Local.History Local.History.Meter
variable {m k N : ℕ}

def refresh (s : Stock m k N) (t : Slip m) (v : Drawer m k) : Action → Run (Stock m k N)
  | .promote => s.save t.key v
  | .replace => chain (s.tick t.key) fun z =>
      chain (s.home t) fun i => z.save i v
  | .retain => s.tick t.key

def update (s : Stock m k N) (t : Slip m) (v : Drawer m k) (U : Bag (Fin m)) (a : Action) :=
  chain (s.refresh t v a) fun z =>
    chain (z.home t) fun i => z.extend i U

def target (s : Stock m k N) (t : Slip m) : Action → Run (Option ℕ)
  | .promote => .step (some t.key) 8
  | .replace => chain (s.home t) fun i => .step (some i) 8
  | .retain => .step none 8

variable (s : Stock m k N) (t : Slip m) (v : Drawer m k) (U : Bag (Fin m)) (a : Action)

theorem refresh_val (h : s.spec.addressable t.spec N) :
    (s.refresh t v a).val.spec = Meter.refresh s.spec t.spec v.spec a := by
  obtain ⟨_,hi,hj⟩ := h
  change t.key ≤ N at hi
  change (s.home t).val ≤ N at hj
  cases a
  · exact s.save_val hi v
  · change ((s.tick t.key).val.save (s.home t).val v).val.spec = _
    rw [save_val _ hj,s.tick_val hi,home_val]
    rfl
  exact s.tick_val hi

theorem refresh_size : (s.refresh t v a).val.size = s.size := by cases a <;> rfl

theorem update_val (h : s.spec.addressable t.spec N) :
    (s.update t v U a).val.spec =
      Meter.updated s.spec t.spec v.table.spec U.view v.mem.model a := by
  have hs := s.refresh_size t v a
  have ht : (s.refresh t v a).val.size ≤ N := by rw [hs]; exact h.1
  simp only [update,chain,extend_val _ ht]
  change _ = (Meter.refresh s.spec t.spec v.spec a).extend
    ((Meter.refresh s.spec t.spec v.spec a).home t.spec) U.view
  rw [← s.refresh_val t v a h]
  rfl

@[simp] theorem target_val : (s.target t a).val = Meter.target s.spec t.spec a := by
  cases a <;> rfl

theorem refresh_cost : Charge (s.refresh t v a) (6*price (N+1)+344) := by
  cases a <;> rw [refresh]
  · exact (s.save_cost _ _).weaken (by omega)
  · apply Charge.weaken ((s.tick_cost _).chain ((s.home_cost _).chain (save_cost _ _ _)))
    omega
  exact (s.tick_cost _).weaken (by omega)

theorem update_cost : Charge (s.update t v U a) (9*price (N+1)+532) := by
  unfold update
  apply Charge.weaken ((s.refresh_cost _ _ _).chain
    ((home_cost _ _).chain (extend_cost _ _ _)))
  omega

theorem target_cost : Charge (s.target t a) (price (N+1)+76) := by
  cases a <;> rw [target]
  · exact (Charge.step _ _).weaken (by omega)
  · exact Charge.chain (b:=8) (s.home_cost _) (Charge.step _ _)
  exact (Charge.step _ _).weaken (by omega)

end Rank2.OnlineLocal.Stock
