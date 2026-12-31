import Rank2.History.Tick
import Rank2.History.New

/-! Three cases of renewal: promote on the last paid visit, replace
the shared cell for a large drop, otherwise discard the trial. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}

def drop (a : Shelf m k) (t : Handle m) (Y : Archive k) :=
  (a.old t).mem.potential - Y.potential

def renew (a : Shelf m k) (t : Handle m) (S : Area m) (Y : Archive k) :=
  if a.due t.key then a.save t.key (a.answer t S Y) else
    if ticket k ≤ a.drop t Y then (a.tick t.key).save (a.home t) (a.answer t S Y)
    else a.tick t.key

structure Progress (a a' : Shelf m k) (t : Handle m) (Y : Archive k) : Prop where
  valid : a'.Valid
  grows : a.Grows a'
  same : a'.size = a.size
  charged : t.hops+1 ≤ (a'.item t.key).visits
  cost : a'.reserve + a.drop t Y ≤ a.reserve + rate k

theorem Ready.promotion (hr : a.Ready t S) (hd : a.due t.key)
    (hy : Y.potential ≤ (a.old t).mem.potential) :
    Progress a (a.save t.key (a.answer t S Y)) t Y := by
  have hv := hr.valid
  have hi := hr.ok.key
  have hn : ¬ a.active t.key := by unfold active; unfold due at hd; omega
  have hc : (a.answer t S Y).Bound (a.item t.key).level := by
    rw [hv.upper _ hi hn]
    exact (hr.follows hy).bound hr.bounded
  have hx : a.room t.key ⊆ (a.answer t S Y).table.area := by
    change _ ⊆ (a.proposed t S).area
    rw [hr.larger.2]; exact Finset.subset_union_left
  refine ⟨hv.save hi hc,hv.grow_save hi hx,rfl,?_,?_⟩
  · simp only [save,Function.update_self]; exact hr.ok.less
  · exact (hv.paid (c:=a.answer t S Y) hi hd hy).trans
      (Nat.add_le_add_left (Nat.le_add_left ..) _)

theorem Ready.pulse (hr : a.Ready t S) :
    t.hops + 1 ≤ ((a.tick t.key).item t.key).visits := by
  simp only [tick,ite_true]
  exact le_min hr.ok.less (Nat.add_le_add_right hr.ok.earned _)

theorem Ready.replace (hr : a.Ready t S) (hd : ¬a.due t.key)
    (hy : Y.potential ≤ (a.old t).mem.potential) (he : ticket k ≤ a.drop t Y) :
    Progress a ((a.tick t.key).save (a.home t) (a.answer t S Y)) t Y := by
  have ht := hr.valid.tick hr.ok.key hd
  have hf := hr.follows hy
  have hc := hf.heavy hr.bounded he
  have hs : (a.tick t.key).active (a.home t) :=
    (hr.valid.tick_status hr.ok.key hd _).mpr hr.saved
  have hx : (a.tick t.key).room (a.home t) ⊆ (a.answer t S Y).table.area := by
    rw [ht.room_eq hr.before hs]; exact Layout.Extends.mono hf.extendsTable
  have hg := ht.grow_save hr.before hx
  refine ⟨ht.save hr.before hc,(hr.valid.grow_tick hr.ok.key).trans hg,rfl,
    hr.pulse.trans (hg.visits _ hr.ok.key),?_⟩
  have hb := save_reserve (a:=a.tick t.key) hr.before (a.answer t S Y)
  rw [weight,ite_eq_left hs] at hb
  have hu := hr.valid.tick_reserve hr.ok.key hd
  change _ + (a.old t).mem.potential = _ + Y.potential at hb
  unfold drop rate
  omega

theorem Ready.progress (hr : a.Ready t S) (hy : Y.potential ≤ (a.old t).mem.potential) :
    Progress a (a.renew t S Y) t Y := by
  rw [renew]
  split
  · next hd => exact hr.promotion hd hy
  next hd =>
    split
    · next he => exact hr.replace hd hy he
    next he =>
      refine ⟨hr.valid.tick hr.ok.key hd,hr.valid.grow_tick hr.ok.key,rfl,hr.pulse,?_⟩
      have := hr.valid.tick_reserve hr.ok.key hd
      unfold rate
      omega
end Shelf
end Rank2.Local.History
