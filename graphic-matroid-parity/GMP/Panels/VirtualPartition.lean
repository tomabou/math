import GMP.Panels.VirtualBook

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
variable {b c : Bool} {r w : Row n m}

open Commit
variable {bits : Array Bool}

theorem book_info (r : Row n m) (bits : Array Bool) :
    (h.book bits).info r.val = h.word r := rfl

theorem book_zone (r : Row n m) (bits : Array Bool) :
    Commit.zone (h.book bits) h.order r = (h.order r).toFinset := by
  rw [Commit.zone,orbit,h.book_info]
  split
  · next e => simp [h.small_single e]
  rfl

theorem zone_iff :
    w ∈ Commit.zone (h.book bits) h.order r ↔ h.same r w := by
  rw [h.book_zone,List.mem_toFinset,h.mem_order]

theorem width_high (high : 3 ≤ (h.word r).kind) :
    Commit.extent (h.book bits) r = (h.order r).length := by
  rw [Commit.extent,Book.sizeOfList,h.book_info,ite_eq_right (Nat.not_lt_of_ge high)]
  exact (h.book_lists bits high).length

theorem high_iff (same : h.same r w) :
    3 ≤ (h.word r).kind ↔ 3 ≤ (h.word w).kind := by
  rcases h.peer_cases same with rfl|⟨_,_,a,b,_⟩
  · rfl
  exact iff_of_true (h.shell_at_info a).1 (h.shell_at_info b).1

theorem partition (bits : Array Bool) : Partition (h.book bits) h.order := by
  refine ⟨fun _ => h.zone_iff.mpr rfl,?_,?_⟩
  · intro r
    rw [h.book_zone,List.toFinset_card_of_nodup (h.order_nodup _)]
    by_cases e : 3 ≤ (h.word r).kind
    · exact le_of_eq (h.width_high e)
    rw [Commit.extent,Book.sizeOfList,h.book_info,ite_eq_left (Nat.lt_of_not_ge e)]
    exact Nat.zero_le _
  intro r w mem
  have same := h.zone_iff.mp mem
  constructor
  · rw [h.book_zone,h.book_zone,h.same_order same]
  by_cases e : 3 ≤ (h.word r).kind
  · rw [h.width_high e,h.width_high ((h.high_iff same).mp e),h.same_order same]
  have f := mt (h.high_iff same).mpr e
  rw [Commit.extent,Commit.extent,Book.sizeOfList,Book.sizeOfList,h.book_info,h.book_info,
    ite_eq_left (Nat.lt_of_not_ge e),ite_eq_left (Nat.lt_of_not_ge f)]

theorem area_zero (x : Row n m) : (h.word x).kind = 0 ↔ h.unpack x = none := by
  rw [h.unpack_empty,allocatedRow]
  simp

end GMP.Panels.FrozenChart
