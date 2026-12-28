import GMP.Panels.VirtualAddress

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

noncomputable def unpack (r : Row n m) :=
  if e : h.allocatedRow r then some (h.row_cover e).choose else none

theorem unpack_iff : h.unpack r = some v ↔
    h.printed v (second r) ∧ h.position v (second r) = r := by
  rw [unpack]
  split
  · next e =>
    obtain ⟨ok,eq⟩ := (h.row_cover e).choose_spec
    exact ⟨fun same => (Option.some.inj same) ▸ And.intro ok eq,fun h' =>
      congrArg some (h.position_inj (eq.trans h'.2.symm)).1⟩
  · next e =>
    exact iff_of_false (by simp) fun g => e (g.2 ▸ h.at_position g.1)

theorem unpack_pos (ok : h.printed v b) : h.unpack (h.position v b) = some v := by
  rw [h.unpack_iff,h.position_side]
  exact ⟨ok,rfl⟩

theorem unpack_empty : h.unpack r = none ↔ ¬h.allocatedRow r := by
  unfold unpack
  split <;> simp_all

theorem printed_primary (v : h.Tile) : h.printed v false := fun e => nomatch e

theorem word_of (eq : h.unpack r = some v) : h.word r = h.info v := by
  obtain ⟨ok,e⟩ := h.unpack_iff.mp eq
  exact (congrArg h.word e).symm.trans (h.read_word ok)

theorem empty_word (e : ¬h.allocatedRow r) : h.word r = blank := by
  rw [h.physical_word]
  rw [allocatedRow,h.physical_word,GMP.Shell.entry] at e
  rw [GMP.Shell.entry]
  split at e
  · next used =>
    rw [ite_eq_left used]
    have size : r.val / 2 < h.rawSlots.size := by
      rw [h.slot_count]
      have bound : r.val < 2*numRecords n m := r.isLt
      omega
    by_cases u : r.val/2 < a.positions.size
    · rw [h.prepared.physical.primary _ u]
      rw [h.prepared.physical.primary _ u] at e
      simp only [GMP.Shell.Layout.main] at e ⊢
      split_ifs at e ⊢ <;> try rfl
      all_goals
        simp only [GMP.Shell.Layout.direct,GMP.Shell.Layout.shellRecord,GMP.Shell.Layout.ordered,
          GMP.Shell.Layout.source] at e
        first | exact (e (Nat.succ_ne_zero _)).elim | split_ifs at e <;> exact (e (Nat.succ_ne_zero _)).elim
    · obtain ⟨H,hH,j,hj,up,id⟩ := h.prepared.physical.cover _ (Nat.le_of_not_gt u) size
      rw [id,h.prepared.physical.zero _ hH _ hj up,GMP.Shell.Layout.extra] at e ⊢
      split_ifs at e ⊢
      · simp only [GMP.Shell.Layout.shellRecord,GMP.Shell.Layout.ordered] at e
        split_ifs at e <;> exact (e (Nat.succ_ne_zero _)).elim
      rfl
  · next off => exact ite_eq_right off

def rank (r : Row n m) := (h.word r).level

theorem rank_of (eq : h.unpack r = some v) : h.rank r = h.floorLevel v := by
  rw [rank,h.word_of eq,h.info_level]

theorem rank_bound (r : Row n m) : h.rank r ≤ k+1 := by
  by_cases e : h.allocatedRow r
  · exact (h.rank_of (v := (h.row_cover e).choose)
      (h.unpack_iff.mpr (h.row_cover e).choose_spec)).trans_le (h.floor_bound _)
  rw [rank,h.empty_word e]
  exact Nat.zero_le _

end GMP.Panels.FrozenChart
