import GMP.Panels.VirtualTile

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}

def rawSlots (_h : FrozenChart G s t k a) :=
  (GMP.Shell.Layout.records a.positions m (2*k+1)).1

def pack (_h : FrozenChart G s t k a) :=
  (GMP.Shell.setup a.positions a.scans m (2*k+1) (k+1)).1

theorem prepared : GMP.Shell.Prepared a.positions a.scans m (2*k+1) (k+1) h.rawSlots h.pack :=
  (GMP.Shell.setup_spec h.layout a.scans (k+1)).1

theorem slot_count : h.rawSlots.size = numRecords n m := by
  rw [h.prepared.physical.size,h.positions.size]
  rfl

theorem row_count : h.pack.1.1.size = numRows n m := by
  rw [h.prepared.dim.1,h.positions.size]
  rfl

theorem origin_slot (z : h.roots) :
    readAt h.rawSlots (num (unitRow m (2*m+n) z.val)) =
      GMP.Shell.Layout.source (num (unitRow m (2*m+n) z.val)) := by
  let x := unitRow m (2*m+n) z.val
  have e : (GMP.Shell.Layout.atName a.positions (num x)).source = true :=
    (h.source_iff x).mpr ⟨z,rfl⟩
  rw [h.prepared.physical.primary _ (h.id_bound x)]
  simp only [GMP.Shell.Layout.main,(positive x).ne',ite_false,e,ite_true]
  rfl

theorem scanned_slot (d : h.present (.inl J) j) (key : h.scanned J j x) :
    readAt h.rawSlots (num x) = h.record (.inl J) j (some x) := by
  have src : (GMP.Shell.Layout.atName a.positions (num x)).source = false := h.scan_retired key
  have e : GMP.Shell.Layout.owner a.positions (num x) = h.topID J := h.scan_owner key
  rw [h.prepared.physical.primary _ (h.id_bound x)]
  simp only [GMP.Shell.Layout.main,(positive x).ne',ite_false,src,Bool.false_eq_true,
    e,(h.id_pos J).ne',h.scan_step key]
  exact ite_eq_left ⟨(h.positions.scanned _).mpr key.2.1,d.2.1.ne',d.1⟩

theorem vacant_slot (d : h.present (.inl J) j) :
    readAt h.rawSlots (h.zeroSlot J j) = h.record (.inl J) j none := by
  have upto : j ≤ h.depth J := d.2.2
  rw [zeroSlot,h.prepared.physical.zero (h.topID J) (h.id_bound (h.bud J.val)) _
    d.2.1 (upto.trans (h.depth_bound J))]
  exact ite_eq_left ⟨(h.id_pos J).ne',upto,d.1⟩

theorem direct_slot (odd : h.odd (.inr p)) :
    readAt h.rawSlots (num (h.first (.inr p))) = h.record (.inr p) 1 none := by
  let x := h.first (.inr p)
  have src : (GMP.Shell.Layout.atName a.positions (num x)).source ≠ true := by
    intro e
    obtain ⟨z,hz⟩ := (h.source_iff x).mp e
    simp [x,first,unitRow] at hz
  have up : num x ≤ 2*m := (Tree.inputId_bounds (p.val,false)).2
  have parity : num x % 2 = 1 := by rw [show x = h.first (.inr p) from rfl,h.direct_index]; omega
  have own : GMP.Shell.Layout.owner a.positions (num x) = 0 := h.direct_raw p
  rw [h.prepared.physical.primary _ (h.id_bound x)]
  simp only [GMP.Shell.Layout.main,(positive x).ne',ite_false,src,own,ite_true]
  have pass : GMP.Shell.Layout.odd (GMP.Shell.Layout.atName a.positions (num x)) := odd
  simp only [up,parity,pass,and_self,ite_true]
  rfl

theorem at_slot (v : h.Tile) : readAt h.rawSlots (h.slotId v) = h.info v := by
  rcases v with z | ⟨J|p,j,_|x,live,e⟩
  · exact h.origin_slot z
  · exact h.vacant_slot live
  · exact h.scanned_slot live e
  · exact h.direct_slot live.1
  · exact False.elim e

end GMP.Panels.FrozenChart
