import Rank2.Internal.SeatPacket
import Rank2.History.Book

/-! Form the requested area by extending a single active cell. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}

def home (a : Shelf m k) (t : Handle m) := (a.item t.key).base
def old (a : Shelf m k) (t : Handle m) := a.cell (a.home t)
def piece (t : Handle m) (S : Area m) := t.part ∪ S
def extra (a : Shelf m k) (t : Handle m) (S : Area m) :=
  (a.item t.key).offset ∪ piece t S

def proposed (a : Shelf m k) (t : Handle m) (S : Area m) : Layout m (slots k) :=
  Layout.Seat.pack (a.old t).table (a.item t.key).offset t.part S

def answer (a : Shelf m k) (t : Handle m) (S : Area m) (Y : Archive k) : Cell m k :=
  ⟨a.proposed t S,Y⟩

structure Ready (a : Shelf m k) (t : Handle m) (S : Area m) : Prop where
  valid : a.Valid
  ok : a.Well (k^2+1) t
  packet : S.card ≤ History.packet k

namespace Ready
variable (hr : a.Ready t S)
include hr

theorem size : (piece t S).card ≤ History.strip k := by
  apply (union_size hr.ok.small hr.packet).trans
  rw [← Nat.mul_succ]
  exact Nat.mul_le_mul_left _ hr.ok.less

theorem more : (a.extra t S).card ≤ strip k + strip k :=
  union_size (hr.valid.length _ hr.ok.key) hr.size

theorem before : a.home t < a.size := hr.valid.base _ hr.ok.key

theorem saved : a.active (a.home t) := hr.valid.known _ hr.ok.key

theorem bounded : (a.old t).Bound (a.item (a.home t)).level :=
  hr.valid.bound _ hr.before hr.saved

theorem fits : ((a.old t).table.area ∪ a.extra t S).card ≤ slots k := by
  apply hr.bounded.fits hr.valid.positive _ hr.more
  apply (hr.valid.up hr.ok.key).trans
  exact group_limit hr.valid.positive ((Nat.le_add_right ..).trans hr.ok.depth)

theorem larger : (a.old t).table.Extends (a.proposed t S) ∧
    (a.proposed t S).area = a.room t.key ∪ piece t S := by
  unfold room
  rw [Finset.union_assoc]
  exact Layout.Seat.pack_ok (A:=(a.item t.key).offset) (B:=t.part) (C:=S) hr.fits

theorem keeps : t.past ∪ S ⊆ (a.proposed t S).area := by
  rw [hr.larger.2,piece,← Finset.union_assoc]
  exact Finset.union_subset_union hr.ok.included (Finset.Subset.refl _)

theorem follows (hd : Y.potential ≤ (a.old t).mem.potential) :
    (a.old t).Follows (a.answer t S Y) := by
  refine ⟨?_,hr.larger.1,hd⟩
  change (a.proposed t S).area.card ≤ _
  rw [hr.larger.2,room,Finset.union_assoc]
  exact union_size le_rfl hr.more

end Ready
end Shelf
end Rank2.Local.History
