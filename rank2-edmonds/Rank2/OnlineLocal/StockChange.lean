import Rank2.OnlineLocal.Stock

/-! Finite shelf updates. Each change touches one owner and at most
one drawer. All slots, including the initial blank slot, are backed by
the same sparse dictionaries. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Stock
open Online Local Local.History
variable {m k N i : ℕ}

def home (s : Stock m k N) (t : Slip m) : Run ℕ :=
  chain (s.item t.key) fun u => .step u.base 8

def old (s : Stock m k N) (t : Slip m) : Run (Drawer m k) :=
  chain (s.home t) s.cell

@[simp] theorem home_val (s : Stock m k N) (t : Slip m) :
    (s.home t).val = s.spec.home t.spec := rfl

@[simp] theorem old_val (s : Stock m k N) (t : Slip m) :
    (s.old t).val.spec = s.spec.old t.spec := rfl

theorem home_cost (s : Stock m k N) (t : Slip m) :
    Charge (s.home t) (price (N+1)+52) := by
  unfold home
  exact Charge.chain (b:=8) (s.item_cost _) (Charge.step _ _)

theorem old_cost (s : Stock m k N) (t : Slip m) :
    Charge (s.old t) (2*price (N+1)+96) := by
  unfold old
  exact ((s.home_cost _).chain (s.cell_cost _)).weaken (by omega)

def tick (s : Stock m k N) (i : ℕ) : Run (Stock m k N) :=
  chain (s.item i) fun u =>
    chain (s.owners.set i {u with visits := Nat.min k (u.visits+1)}) fun a =>
      .step {s with owners := a} 16

def save (s : Stock m k N) (i : ℕ) (v : Drawer m k) : Run (Stock m k N) :=
  chain (s.item i) fun u =>
    chain (s.owners.set i ⟨u.level,i,.empty _,k⟩) fun a =>
      chain (s.cells.set i v) fun b => .step ⟨s.size,a,b⟩ 24

def extend (s : Stock m k N) (i : ℕ) (U : Bag (Fin m)) : Run (Stock m k N) :=
  chain (s.item i) fun u =>
    chain (s.owners.set s.size ⟨u.level+1,i,U,0⟩) fun a =>
      .step ⟨s.size+1,a,s.cells⟩ 16

theorem tick_val (s : Stock m k N) (h : i ≤ N) :
    (s.tick i).val.spec = s.spec.tick i := by
  simp only [tick,chain,Run.step,spec,Shelf.tick]
  rw [Box.display_set _ _ _ _ _ h]
  congr 1
  funext j
  by_cases he : j = i
  · subst j
    rw [Function.update_self,ite_eq_left rfl]
    rfl
  rw [Function.update_of_ne he,ite_eq_right he]

theorem save_val (s : Stock m k N) (h : i ≤ N) (v : Drawer m k) :
    (s.save i v).val.spec = s.spec.save i v.spec := by
  simp only [save,chain,Run.step,spec,Shelf.save]
  rw [Box.display_set _ _ _ _ _ h,Box.display_set _ _ _ _ _ h]
  simp only [Clerk.spec,Bag.view_empty]
  rfl

theorem extend_val (s : Stock m k N) (h : s.size ≤ N) (i : ℕ) (U : Bag (Fin m)) :
    (s.extend i U).val.spec = s.spec.extend i U.view := by
  simp only [extend,chain,Run.step,spec,Shelf.extend]
  rw [Box.display_set _ _ _ _ _ h]
  rfl

theorem tick_cost (s : Stock m k N) (i : ℕ) :
    Charge (s.tick i) (2*price (N+1)+104) := by
  unfold tick
  apply Charge.weaken ((s.item_cost _).chain
    ((Box.set_cost _ _ _).chain (Charge.step _ _)))
  omega

theorem save_cost (s : Stock m k N) (i : ℕ) (v : Drawer m k) :
    Charge (s.save i v) (3*price (N+1)+156) := by
  unfold save
  apply Charge.weaken ((s.item_cost _).chain
    ((Box.set_cost _ _ _).chain ((Box.set_cost _ _ _).chain (Charge.step _ _))))
  omega

theorem extend_cost (s : Stock m k N) (i : ℕ) (U : Bag (Fin m)) :
    Charge (s.extend i U) (2*price (N+1)+104) := by
  unfold extend
  apply Charge.weaken ((s.item_cost _).chain
    ((Box.set_cost _ _ _).chain (Charge.step _ _)))
  omega

end Rank2.OnlineLocal.Stock
