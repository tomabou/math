import GMP.Panels.VirtualStage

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

def printed (v : h.Tile) (b : Bool) := b = true → h.floorLevel v = k+1

def position (v : h.Tile) (b : Bool) : Row n m :=
  ⟨2*h.slotId v+b.toNat,by
    have := h.raw_bound v
    unfold numRows
    cases b <;> simp <;> omega⟩

def word (r : Row n m) := readAt h.pack.1.1 r.val

def allocatedRow (r : Row n m) := (h.word r).kind ≠ 0

def second (r : Row n m) := decide (r.val%2 = 1)

theorem position_side (v : h.Tile) (b : Bool) : second (h.position v b) = b := by
  cases b <;> simp [second,position]

theorem quotient (v : h.Tile) (b : Bool) : (h.position v b).val / 2 = h.slotId v := by
  cases b <;> simp [position]
  omega

theorem position_inj {v' : h.Tile} (eq : h.position v b = h.position v' c) :
    v = v' ∧ b = c := by
  constructor
  · apply h.injective_slot
    rw [← h.quotient v b,← h.quotient v' c,eq]
  rw [← h.position_side v b,← h.position_side v' c,eq]

theorem physical_word (r : Row n m) :
    h.word r = GMP.Shell.entry h.rawSlots (k+1) r.val := by
  rw [word,readAt,h.prepared.rows.contents _ (by rw [h.slot_count]; exact r.isLt)]
  rfl

theorem read_word (ok : h.printed v b) : h.word (h.position v b) = h.info v := by
  rw [h.physical_word,GMP.Shell.entry]
  rw [h.quotient,h.at_slot]
  cases b with
  | false => exact ite_eq_left (.inl (by simp [position]))
  | true => exact ite_eq_left (.inr ⟨h.meta_active _,(h.info_level v).trans (ok rfl)⟩)

theorem at_position (ok : h.printed v b) : h.allocatedRow (h.position v b) := by
  rw [allocatedRow,h.read_word ok]
  exact h.meta_active _

theorem row_cover (e : h.allocatedRow r) :
    ∃ v, h.printed v (second r) ∧ h.position v (second r) = r := by
  have size : r.val / 2 < h.rawSlots.size := by
    rw [h.slot_count]
    have bound : r.val < 2*numRecords n m := r.isLt
    omega
  rw [allocatedRow,h.physical_word,GMP.Shell.entry] at e
  split at e
  · next on =>
    obtain ⟨v,id⟩ := h.slot_cover size e
    refine ⟨v,?_,?_⟩
    · intro hi
      rw [second,decide_eq_true_eq] at hi
      have c := (on.resolve_left (by omega)).2
      rw [← id,h.at_slot,h.info_level] at c
      exact c
    · apply Fin.ext
      simp only [position,second,id]
      by_cases h : r.val%2 = 1 <;> simp [h] <;> omega
  exact (e rfl).elim

end GMP.Panels.FrozenChart
